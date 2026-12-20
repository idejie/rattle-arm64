"""Run in the Linux workspace once official binaries and Rust ports exist."""
from pathlib import Path
import sys, subprocess as sp, hashlib, json, statistics, time, zlib, random
root=Path(__file__).resolve().parents[1]
out=root/'results'
out.mkdir(exist_ok=True)
rt=root/'upstream/rattle/bazel-bin/examples'
if not rt.is_dir():
    rt,=root.glob('.cache/bazel/_bazel_dj/*/execroot/_main/bazel-out/k8-fastbuild/bin/examples')
rs=root/'build/bench/rust-v3'
def call(argv,data=b''):
    p=sp.run(argv,input=data,capture_output=True,check=True,timeout=600)
    return p.stdout
def report(name,row):
    print(name,row,flush=True)
    (out/(name+'.json')).write_text(json.dumps(row,indent=2))
def digest(data):
    return hashlib.sha256(data).hexdigest()
def compare(binaries,data,check,rounds=3):
    results={}
    for i in range(rounds+1):
        pairs=list(binaries.items())
        for name,cmd in (pairs if i%2==0 else pairs[::-1]):
            start=time.perf_counter_ns()
            response=call(cmd,data)
            dt=(time.perf_counter_ns()-start)/1e6
            check(response)
            r=results.setdefault(name,dict(sha256=digest(response),ms=[]))
            assert r['sha256']==digest(response)
            if i:r['ms'].append(dt)
    for r in results.values():r['median_ms']=statistics.median(r['ms'])
    return results
def expr():
    text=b'1 2 add 7 mul neg\n'
    elf=call([rt/'exprc/cli/cli'],text)
    path=out/'expr.elf'
    path.write_bytes(elf)
    path.chmod(0o700)
    assert call([path])==b'-21\n'
    reference=call([rs/'cli.bin'],text)
    report('exprc',dict(stdout=-21,rattle=digest(elf),rust=digest(reference),same=elf==reference))
def rays():
    driver=rt/'ray_tracer/demo/demo'
    for name in ['stairs','town','room','desk','hall']:
        args=[name,'160','90']
        data=call([driver,'save',*args])
        def check(p):
            assert p.startswith(b'P6 160 90 255\n') and len(p)==43214
        pair={'rattle':[rt/'ray_tracer/claim/claim'],'rust':[rs/'claim.bin']}
        row=compare(pair,data,check)
        row['input']=digest(data)
        (out/(name+'.scene')).write_bytes(data)
        buffers=[]
        for k,v in pair.items():
            pixels=call(v,data)
            (out/(name+'-'+k+'.ppm')).write_bytes(pixels)
            buffers.append(pixels.split(b'\n',1)[1])
        a,b=buffers
        row['changed_pixels']=sum(a[i:i+3]!=b[i:i+3] for i in range(0,len(a),3))
        row['max_channel_delta']=max(abs(x-y) for x,y in zip(a,b))
        report(name,row)
    large=call([driver,'fast','room','1920','1080'])
    assert large.startswith(b'P6 1920 1080 255\n') and len(large.split(b'\n',1)[1])==1920*1080*3
    (out/'room-hd.ppm').write_bytes(large)
def codec(variant):
    folder=rt/'zlib'
    rng=random.Random(11)
    for x in [b'',b'hello\n',bytes(range(256))*32,bytes(rng.getrandbits(8) for _ in range(10000)),b'apple-arm64\n'*10000]:
        compressed=call([folder/'compress/compress','6'],x)
        assert zlib.decompress(compressed)==x
        for buf in (compressed,zlib.compress(x)):
            assert call([folder/'decompress/decompress'],buf)==x
    source=(root/'upstream/rattle/examples/ray_tracer/README.md').read_bytes()
    data=(source*100)[:1048576]
    drivers={'rattle':folder/'benchmark/drivers/rattle/driver'}
    drivers['rust']=rs/('driver_'+('lean_zip' if variant=='lean-zip' else 'faster')+'.bin')
    for task,x in [('compress-zlib',data),('decompress-zlib',zlib.compress(data))]:
        sample=out/'sample'
        sample.write_bytes(x)
        row={'input_bytes':len(x),'sha256':digest(x),'roundtrips':5}
        for name,binary in drivers.items():
            p=sp.run([binary,task,'6']+[str(len(x)),str(sample)]*8,capture_output=True,check=True,timeout=180)
            measurements=[]
            offset=0
            for line in p.stderr.splitlines():
                elapsed,count=map(int,line.split())
                buf=p.stdout[offset:offset+count];offset+=count
                assert (zlib.decompress(buf) if task=='compress-zlib' else buf)==data
                measurements.append(elapsed)
            assert len(measurements)==8 and offset==len(p.stdout)
            row[name]=dict(output_sha256=digest(buf),samples_ns=measurements[1:],median_ns=statistics.median(measurements[1:]),written=count)
        report(variant+'-'+task,row)
if sys.argv[1]=='exprc':expr()
elif sys.argv[1]=='ray':rays()
else:codec(sys.argv[1])
