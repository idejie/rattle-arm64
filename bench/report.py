"""Summarize measured Mac and Xeon outputs without conflating the two toolchains."""
import csv,json
from pathlib import Path
root=Path(__file__).resolve().parents[1]
d=root/'build/bench'
out=['# Rattle MIR and Rust benchmarks','','These measurements cover two MIR functions and full Rust ports at revision `3237c149`. See the [official Linux examples and benchmarks](../official/report.md) for the complete x86 Rattle applications.','','## Function timings for Rattle MIR and Rust','','A shared C driver calls each implementation on the same host. Each round makes 20 million calls. After one warm-up round, nine rounds alternate execution order. Median time per call includes loop and call overhead. The checks cover every valid input for these two short functions.','','| Platform | Function | MIR → LLVM (ns) | Rust (ns) | MIR time / Rust time |','|---|---|---:|---:|---:|']
measurements={}
for group in ['micro','linux']:
    for r in csv.DictReader((d/'micro'/(group+'.csv')).open()):
        key=(r['host'],r['arch'],r['function'])
        measurements.setdefault(key,{})[r['frontend']]=r
for (os,arch,fn),values in measurements.items():
    a,b=[values[k] for k in ['mir','rust']]
    assert a['checksum']==b['checksum']
    m,r=map(float,(a['median_ns_call'],b['median_ns_call']))
    host='Xeon 8558P' if os=='Linux' else 'Mac ARM64' if arch=='aarch64' else 'Mac Rosetta'
    out.append(f'| {host} | {fn} | {m:.3f} | {r:.3f} | {m/r:.3f} |')
out+=['','[Mac samples](micro/micro.csv) · [Xeon samples](micro/linux.csv)','','## Rust ports','','The programs below use rustc and carry no Rattle proofs. Direct f32 uses Rust math methods. The port computes in f64, converts to f32, and applies the upstream corrections. These 29 selected rounding cases cannot estimate error rates on typical inputs.','','| Platform | chunks | exprc result | zlib round trips across both variants | Direct f32 | Port |','|---|---|---:|---:|---:|---:|']
platforms=['aarch64','x86_64','linux']
info=[json.loads((d/p/'checks.json').read_text()) for p in platforms]
assert len({i['expr'] for i in info})==1
for p,i in zip(platforms,info):
    assert i['rows']=='passed' and i['hard']=='passed'
    x,y=i['correct_rounding']
    out.append(f"| [{p}]({p}/checks.json) | 230 cases | -21 | {len(i['faster'])+len(i['lean_zip'])}/10 | {x}/29 | {y}/29 |")
out+=['','All three environments generated exprc ELF files with identical hashes. Running the binary on Linux produced −21.','','## Rendering with independently generated scenes','','Each Rust port generated its own 160 × 90 scene in fast mode. The table counts pixels with at least one channel that differs from the Mac ARM64 image, out of 14,400 pixels.','','| Scene | Rosetta | Xeon Linux |','|---|---:|---:|']
for scene in ['room','stairs','town','hall','desk']:
    a,*rest=[(d/p/(scene+'.ppm')).read_bytes().split(b'\n',1)[1] for p in platforms]
    for b in rest:assert len(b)==len(a)==43200
    counts=[sum(a[j:j+3]!=b[j:j+3] for j in range(0,len(a),3)) for b in rest]
    out.append(f'| [{scene}](aarch64/{scene}.png) | {counts[0]} | {counts[1]} |')
assert (d/'aarch64/fixed.ppm').read_bytes()==(d/'x86_64/fixed.ppm').read_bytes()
out+=['','For desk, ARM64 generated 5,186,162 objects and Rosetta generated 5,186,262. Replaying the ARM64 scene through both Mac builds of claim produced identical bytes. The differences in the independently generated Linux scene remain unexplained.','','![Room rendered by the Rust port on Mac](aarch64/room-hd.png)','','[Reproduction guide](../../bench/README.md)']
(d/'report.md').write_text('\n'.join(out)+'\n')
