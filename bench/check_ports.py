"""Run from repository root after building both variants."""
from pathlib import Path
import subprocess as sp,random,sys,hashlib,re,json,zlib,time,platform
base=Path.cwd()
arch=sys.argv[1]
out=base/'build/bench'/arch
def run(exe,*args):
    return sp.check_output(['./'+exe+'.bin',*args],cwd=out,timeout=240)
result={}
for test in ['rows','hard']:
    run(test)
    result[test]='passed'
assert run('expr','1 2 add 7 mul neg')==b'-21\n'
result['expr']=hashlib.sha256((out/'program.elf').read_bytes()).hexdigest()
rng=random.Random(11)
tests=[b'',b'hello\n',bytes(range(256))*32,bytes(rng.getrandbits(8) for i in range(10000)),(b'apple-arm64\n'*10000)]
for name in ['faster','lean_zip']:
    lengths=[]
    for x in tests:
        (out/'input').write_bytes(x)
        run('zbench_'+name)
        buf=(out/'output.z').read_bytes()
        assert zlib.decompress(buf)==x
        lengths.append(len(buf))
    result[name]=lengths
cases=re.findall(r'check\((\w+)\(([^)]+)\), ([^)]+)\);',(out/'hard/main.rs').read_text())
assert len(cases)==29
program='fn main(){\n'
for fn,x,expected in cases:
    program+=f'let x:f32=std::hint::black_box({x});let e:f32={expected};println!("{fn} {x} {{}} {{}} {{}}",x.{fn}().to_bits(),rounding::{fn}(x).to_bits(),e.to_bits());\n'
(out/'raw.rs').write_text(program+'}')
target=arch+('-unknown-linux-gnu' if platform.system()=='Linux' else '-apple-darwin')
sp.run(['rustc','-O','--target',target,'--extern','rounding=librounding.rlib','raw.rs','-o','raw.bin'],cwd=out,check=True)
vals=run('raw').decode()
(out/'rounding.txt').write_text(vals)
result['correct_rounding']=[sum(l.split()[k]==l.split()[4] for l in vals.splitlines()) for k in (2,3)]
for scene in ['room','stairs','town','hall','desk']:
    ppm=out/(scene+'.ppm')
    if '--render' in sys.argv:
        start=time.perf_counter()
        ppm.write_bytes(run('ray','fast',scene,'160','90'))
        result[scene+'_seconds']=time.perf_counter()-start
    buf=ppm.read_bytes()
    assert len(buf)==43214 and buf.startswith(b'P6 160 90 255\n')
    result[scene]=hashlib.sha256(buf).hexdigest()
(out/'checks.json').write_text(json.dumps(result,indent=2))
print(arch,result)
