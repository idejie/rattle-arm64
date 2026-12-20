"""Replay native Linux scene bytes through the two Mac Rust builds."""
from pathlib import Path
import hashlib,json,subprocess as sp,time,statistics,sys
d=Path(__file__).resolve().parents[1]/'build'
out=d/'official'
for scene in sys.argv[1:]:
    info=json.loads((out/(scene+'.json')).read_text())
    source=(out/(scene+'.scene')).read_bytes()
    assert hashlib.sha256(source).hexdigest()==info['input']
    pixels=(out/(scene+'-rattle.ppm')).read_bytes()
    assert hashlib.sha256(pixels).hexdigest()==info['rattle']['sha256']
    result={}
    for arch in ['aarch64','x86_64']:
        samples=[]
        for i in range(4):
            start=time.perf_counter()
            frame=sp.check_output([d/'bench'/arch/'claim.bin'],input=source,timeout=300)
            elapsed=time.perf_counter()-start
            if i:samples.append(elapsed)
        assert len(frame)==len(pixels)
        changed=sum(frame[j:j+3]!=pixels[j:j+3] for j in range(14,len(frame),3))
        result[arch]=dict(ms=[1000*t for t in samples],median_ms=1000*statistics.median(samples),changed_pixels=changed,sha256=hashlib.sha256(frame).hexdigest())
        (out/(scene+'-'+arch+'.ppm')).write_bytes(frame)
    (out/(scene+'-mac.json')).write_text(json.dumps(result,indent=2))
    print(scene,result,flush=True)
