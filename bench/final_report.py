from pathlib import Path
import json,hashlib
d=Path(__file__).resolve().parents[1]/'build/official'
def read(name):
    return json.loads((d/(name+'.json')).read_text())
def sha(data):
    return hashlib.sha256(data).hexdigest()
log=(d/'linux.log').read_text()
assert 'Executed 17 out of 17 tests: 17 tests pass.' in log
assert 'Stages 4 and 5 are equal.' in log
assert 'comparison complete' in (d/'official.log').read_text()
r=['# Official Rattle examples and Rust benchmarks','',
'The experiments use [revision 3237c149](https://github.com/anthropics/rattle/tree/3237c1496bb7566637d2bacf51c67d8c984d4e56). The native Linux x86-64 bootstrap completed stages 0–5 on an Intel Xeon Platinum 8558P. Stages 4 and 5 produced identical bytes. Compiler SHA-256 was `f33002fbf311d44a0c1d4df229dbcbed5bdb06e401a992fb12f615fdc35747e0`. This agreement establishes reproducibility for this run only.','',
'**All 17 official examples tests passed** on Linux x86-64, covering chunks (5), exprc (2), ray_tracer (6), and rounding (4). Three zlib variants ran separately. See the [bootstrap and Bazel log](linux.log), [variant and benchmark log](official.log), and [reproduction guide](../../bench/README.md).','',
'## Measurement setup','',
'Linux tests ran on logical CPUs 60–71 of a shared x86-64 host. Rattle used upstream build targets. The Rust ports used nightly-2026-08-15, -O, and x86-64-v3. They omit proofs and specifications, use standard Rust threading, math, and allocation APIs, and use portable fallbacks for assembly. The tables list the Rattle AVX-512 variant separately. This run covers selected inputs and makes no claim of equivalent proof coverage.','',
'**All full applications on macOS used Rust ports.** The Apple M5 Max ran macOS 27.0.1 with native ARM64 and x86_64 under Rosetta. The Mac benchmark using MIR from the upstream Rattle reference frontend covers [two upstream functions](../bench/report.md).','',
'## 1. Expressions, chunking, and correct rounding','',
'Both implementations received identical inputs in alternating order. The table reports median process time across 11 rounds after one warm-up. Startup, library initialization, and I/O contribute to these short runs, so the timings cannot isolate individual functions or instructions.','',
'| Task | Rattle (ms) | Rust (ms) | Check |','|---|---:|---:|---|']
for n,desc in [('exprc','`1 2 add 7 mul neg` produced an ELF that returned −21 on stdout'),('chunks','230 length and chunk combinations'),('rounding','Bitwise agreement on 29 hard cases across 20 functions')]:
    t=read(n+'-process')
    r.append(f"| [{n}]({n}-process.json) | {t['rattle_median_ms']:.3f} | {t['rust_median_ms']:.3f} | {desc} |")
e=read('exprc')
assert e['same'] and e['stdout']==-21 and sha((d/'expr.elf').read_bytes())==e['rattle']
r+=['',f"Both exprc implementations produced the same [Linux ELF](expr.elf) of {(d/'expr.elf').stat().st_size} bytes. The CLI used the upstream default build. The other two tests used O3 binaries. The chunks library has proofs, while its upstream test driver declares `proved=False`.",'','The Rust rounding port computes in f64, converts to f32, and applies upstream corrections. Direct Rust f32 methods matched 14 of 29 expected results on Mac ARM64, 15 under Rosetta, and 20 on Linux x86. The selected hard cases cannot estimate general math library error rates.','',
'## 2. zlib','',
'Each variant processed empty input, hello, a byte sequence, seeded random data, and repeated text. Rattle and system zlib decoded each other’s streams. The upstream driver used level 6 and a 1 MiB input made by repeating the ray_tracer README. All decompression runs used the same 19,011-byte stream. Each process ran one warm-up and seven measured iterations. The table reports medians. The harness checked each output after timing.','',
'| Variant | Operation | Rattle (ms) | Rust (ms) | Rust time / Rattle time | Output bytes (Rattle / Rust) |','|---|---|---:|---:|---:|---:|']
for v in ['faster','lean-zip','assembly']:
    for mode in ['compress','decompress']:
        name=f'{v}-{mode}-zlib'
        z=read(name)
        assert z['roundtrips']==5
        a,b=z['rattle'],z['rust']
        x,y=a['median_ns']/1e6,b['median_ns']/1e6
        if mode=='decompress':
            assert a['output_sha256']==b['output_sha256']==read(v+'-compress-zlib')['sha256']
        elif v!='assembly':
            assert a['output_sha256']==b['output_sha256']
        r.append(f"| [{v}]({name}.json) | {'Compression' if mode=='compress' else 'Decompression'} | {x:.4f} | {y:.4f} | {y/x:.2f}× | {a['written']:,} / {b['written']:,} |")
r+=['','The faster and lean-zip compressed streams matched their respective Rust hashes. The assembly stream differed from Rust faster and was four bytes longer. All streams decoded correctly. Every decompression output matched the original bytes. Unusually long LLVM compilation required disabling loop vectorization for the Rust lean_deflate crate, limiting the lean-zip compression comparison. The assembly row compares AVX-512 kernels with portable Rust faster, so it combines instruction set and implementation differences.','',
'## 3. Rendering identical scenes','',
'The official demo saved five binary scenes at 160 × 90. Every build read the same bytes. The Mac replay verified each input SHA-256. The claim process includes deserialization, tree construction, rendering, and I/O. Scene generation falls outside the timed region. Each time is the median in milliseconds over three runs after one warm-up. Cross-host comparisons reflect both hardware and software configurations.','',
'| Scene | Xeon Rattle | Xeon Rust | Xeon Rust / Rattle | Mac ARM64 Rust | Mac Rosetta Rust | Rosetta / ARM64 | Xeon Rust pixels differing | Max channel difference |','|---|---:|---:|---:|---:|---:|---:|---:|---:|']
for s in ['stairs','town','room','desk','hall']:
    t=read(s);m=read(s+'-mac')
    for k in ['rattle','rust']:
        assert sha((d/f'{s}-{k}.ppm').read_bytes())==t[k]['sha256']
    assert sha((d/(s+'.scene')).read_bytes())==t['input']
    for arch in ['aarch64','x86_64']:
        assert sha((d/f'{s}-{arch}.ppm').read_bytes())==m[arch]['sha256']==t['rattle']['sha256']
    r.append(f"| [{s}]({s}.json) · [Mac]({s}-mac.json) | {t['rattle']['median_ms']:.2f} | {t['rust']['median_ms']:.2f} | {t['rust']['median_ms']/t['rattle']['median_ms']:.2f}× | {m['aarch64']['median_ms']:.2f} | {m['x86_64']['median_ms']:.2f} | {m['x86_64']['median_ms']/m['aarch64']['median_ms']:.2f}× | {t['changed_pixels']} / 14,400 | {t['max_channel_delta']} / 255 |")
a,b=[(p/'room-hd.ppm').read_bytes().split(b'\n',1)[1] for p in (d,d.parent/'bench/aarch64')]
assert len(a)==len(b)==1920*1080*3
r+=['','Both Mac Rust builds matched the official Rattle output byte for byte on all five fixed inputs. The small differences in Xeon Rust output remain unexplained. Generating scenes independently can introduce larger differences, as the [desk replay](../bench/report.md) shows.','',
f'In a separate full HD run using the upstream README command `fast room 1920 1080`, the official x86 Rattle and Mac ARM64 Rust images differed at {sum(a[i:i+3]!=b[i:i+3] for i in range(0,len(a),3))} pixels. The largest channel difference was {max(abs(x-y) for x,y in zip(a,b))}. Each platform generated its own scene for this run.','','![Room rendered by official Rattle on Xeon](room-hd.png)','','[Mac ARM64 Rust rendering](../bench/aarch64/room-hd.png) · [Official x86 Linux binaries](bin/)']
(d/'report.md').write_text('\n'.join(r)+'\n')
