"""Whole-process timing on Linux incl. loader, runtime and stdout."""
from pathlib import Path
import subprocess as sp,statistics,json,time
base=Path(__file__).resolve().parents[1]
bin=base/'upstream/rattle/bazel-bin/examples'
ports=base/'build/bench/rust-v3'
out=base/'results'
out.mkdir(exist_ok=True)
for name,p,q,stdin in [('chunks','chunks/tests/tests.o3','rows',b''),('rounding','rounding/tests/hard.o3','hard',b''),('exprc','exprc/cli/cli','cli',b'1 2 add 7 mul neg\n')]:
    vals={'rattle':[],'rust':[]}
    binaries=[('rattle',bin/p),('rust',ports/(q+'.bin'))]
    outputs=set()
    for idx in range(12):
        for key,exe in (binaries if idx%2 else binaries[::-1]):
            start=time.perf_counter_ns()
            result=sp.check_output([exe],input=stdin,timeout=60)
            duration=time.perf_counter_ns()-start
            outputs.add(result)
            if idx:vals[key].append(duration/1e6)
    assert len(outputs)==1
    if name=='exprc':
        assert result==(out/'expr.elf').read_bytes()
    for k in ['rattle','rust']:
        vals[k+'_median_ms']=statistics.median(vals[k])
    (out/(name+'-process.json')).write_text(json.dumps(vals,indent=2))
    print(name,vals['rattle_median_ms'],vals['rust_median_ms'],flush=True)
