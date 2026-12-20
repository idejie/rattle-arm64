"""Generate unverified Rust ports from pinned upstream .rt sources. Not a Rattle build."""
from pathlib import Path
import re, subprocess,sys,os
base=Path(__file__).resolve().parents[1]
src=Path(os.getenv('RATTLE_SRC',base/'upstream/rattle'))
out=base/'build/bench'/os.getenv('PORT_DIR',sys.argv[1])
out.mkdir(exist_ok=True,parents=True)
os.chdir(out)
def adapt(s):
    s=re.sub(r'(?m)^\s*#\!?\[(?:total|never_panics|unconfined|derive\(Drop\)|dialect\(Rust\))\]', '',s)
    s=re.sub(r'(?m)^\s*(?:use core::marker::Model;|logic \w+|\w+ >= \d+,)\s*$','',s)
    s=re.sub(r'(?m)^where\s*\n\s*\{','{',s)
    s=s.replace('<level l>','').replace('.destroy_empty()', '.clear()')
    while m:=re.search(r'(?m)^[ \t]*(?:(?:prove|ghost|requires|ensures|panics_only_if|total_if|always)\b[^\n{]*|impl[^{}]*Model for [^{}]* )\{',s):
        n=1;i=m.end()
        while n:
            n+=(s[i]=='{')-(s[i]=='}');i+=1
        s=s[:m.start()]+s[i:].lstrip(';,')
    s=re.sub(r'(?m)^where\s*\{','{',s)
    s=s.replace('use std::thread;', '''mod thread {
        pub fn join<X:Send,Y,A: FnOnce()->X+Send,B: FnOnce()->Y+Send>(a:A,b:B)->(X,Y){
            std::thread::scope(|s|{let t=s.spawn(a);let v=b();(t.join().unwrap(),v)})
        }
    }''')
    s=s.replace('fn main() -> u8','fn main() -> std::process::ExitCode { run().into() }\nfn run() -> u8')
    s=s.replace('use std::alloc::out_of_memory;', 'fn out_of_memory() -> ! { std::process::abort() }')
    s=s.replace('use core::slice::chunk_at_mut;', 'fn chunk_at_mut<T,const N:usize>(s:&mut [T],i:usize)->&mut [T;N] { (&mut s[i..i+N]).try_into().unwrap() }')
    s=s.replace('core::simd::StdFloat','std::simd::StdFloat')
    s=re.sub(r'(?ms)^    for "x86-64[^"]*" \{.*?\n(?=\{)', '',s).replace('asm fn ','fn ')
    if 'pub fn exp2(x: f32)' in s:
        s=re.sub(r'x\.(\w+)\(\)',r'(x as f64).\1() as f32',s.replace('x.to_bits()', 'x .to_bits()'))
    s=s.replace(", level l>",">").replace("std::alloc::out_of_memory()", "std::process::abort()").replace("use std::vec::Zeroable;","").replace("Zeroable + Copy","Default + Copy").replace("all.extend_zeroed(len);","all.resize(len,T::default());")
    return s.replace("use core::simd::{ToBytes", "use core::simd::num::SimdUint;\nuse core::simd::{ToBytes").replace("tokens.extend_zeroed(capacity);","tokens.resize(capacity,Default::default());")
libs={}
def build(name,path,exe=False,driver=None):
    d=Path(name); d.mkdir(exist_ok=True)
    root=src/('' if path.startswith('third_party') else 'examples')/path/'src'
    for f in [*root.rglob('*.rt'),*root.rglob('*.rs')]:
        g=d/f.relative_to(root).with_suffix('.rs');g.parent.mkdir(exist_ok=True,parents=True)
        g.write_text(adapt(f.read_text()))
    if driver: (d/'main.rs').write_text(driver)
    target=name+'.bin' if exe else 'lib'+name+'.rlib'
    cmd=['rustc','--edition=2021','-Zcrate-attr=feature(portable_simd)','--target',sys.argv[1]+('-unknown-linux-gnu' if sys.platform=='linux' else '-apple-darwin'),'--crate-name',name,'-O','-Awarnings','--error-format=short','-L','.','-o',target]
    if os.getenv('V3'):cmd+=['-Ctarget-cpu=x86-64-v3']
    if name=='lean_deflate':cmd+=['-Cno-vectorize-loops']
    for key,l in libs.items():cmd+=['--extern',key+'='+l]
    cmd+=['--crate-type','bin' if exe else 'rlib',str(d/('main.rs' if exe else 'lib.rs'))]
    p=subprocess.run(cmd,capture_output=True,text=True)
    if p.returncode:
        raise SystemExit(name+' '+p.stderr[:1500])
    if not exe:libs[name]=target
    print(name,'OK',flush=True);return True
if build('chunks','chunks'):build('rows','chunks/tests',True)
if build('rounding','rounding'):build('hard','rounding/tests',True)
if build('exprc','exprc'):build('expr','exprc/cli',True,'''mod parse;
fn main(){let s=std::env::args().nth(1).unwrap();let e=parse::parse(s.as_bytes()).unwrap();
print!("{}",exprc::interpret(&e));std::fs::write("program.elf",exprc::compile(e)).unwrap();}''')
build('cli','exprc/cli',True,"""mod parse;
use std::io::{Read,Write};
fn main(){let mut data=Vec::new();std::io::stdin().read_to_end(&mut data).unwrap();
let e=parse::parse(&data).unwrap();std::io::stdout().write_all(&exprc::compile(e)).unwrap();}""")
if build('optics','ray_tracer/optics'):
    for name in ['lanes','plain','ordinary','scenes']:build(name,'ray_tracer/'+name)
    for name in ['avx2/width','kernel','avx2/machine','fast']:
        if not build(name.split('/')[-1],'ray_tracer/'+name):break
    build('claim','ray_tracer/claim',True,(base/'bench/claim.rs').read_text())
    if all(x in libs for x in ['plain','scenes','ordinary']):
        build('ray','ray_tracer/demo',True,adapt((src/'examples/ray_tracer/demo/src/main.rt').read_text()).replace('"fast" => fast::render(&scene),','"fast" => fast::render(&scene),' if 'fast' in libs else ''))
variant=os.getenv('VARIANT','lean_zip')
for name in ['format','bytes','common','checksum']+(['lean_blocks','lean_matches','lean_optimal','lean_deflate','lean_inflate'] if variant=='lean_zip' else ['blocks','deflate','inflate'])+['codec','zip']:
    path={'checksum':'third_party/adler2/checksum','codec':'zlib/variants/'+variant}.get(name, ('third_party/lean-zip/' if name.startswith('lean_') else 'zlib/')+name)
    if not build(name,path):break
else:
    build('driver_'+variant,'zlib/benchmark/drivers/rattle',True,adapt((src/'examples/zlib/benchmark/drivers/rattle/src/main.rt').read_text()).replace('Vec::zeroed(ROOM)','vec![0u8;ROOM]'))
    build('zbench_'+variant,'zlib/reference',True,'''fn main(){let x=std::fs::read("input").unwrap();let mut buf=vec![0;zip::compress_bound(x.len())];
let n=zip::compress(&x,6,&mut buf);buf.truncate(n);std::fs::write("output.z",&buf).unwrap();
let mut y=vec![0;x.len()];assert_eq!(zip::decompress(&buf,&mut y).ok(),Some(x.len()));assert_eq!(x,y);
assert_eq!(format::decode(&buf).unwrap(),x);}''')
