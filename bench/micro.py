"""Matched function tests. Run from the project root with mac/env.sh sourced."""
from pathlib import Path
import re,subprocess as sp,statistics,csv,os,sys,platform
d=Path('build/bench/micro')
d.mkdir(exist_ok=True,parents=True)
linux=platform.system()=='Linux'
def run(*cmd):
    sp.run(cmd,check=True)
cases=[('exprc/src/assembler','mod_rm','3,5',2),('zlib/zip/src/lib','flg','6',1)]
for path,name,args,n in cases:
    if linux:continue
    src=Path('upstream/rattle/examples/'+path+'.rt').read_text()
    fn=re.search(r'(?ms)^fn '+name+r'\(.*?^\}',src)[0]
    rt=d/(name+'.rt')
    rt.write_text(fn+'\nfn main() -> u8 { '+name+'('+args+') }\n')
    run('./mac/rattle','build',rt,'-o',d/name)
    ll=(d/(name+'.ll')).read_text()
    # Export a C ABI word wrapper to avoid narrow-argument ABI differences.
    args32=', '.join(f'i32 %x{i}' for i in range(n))
    casts=''.join(f'%a{i} = trunc i32 %x{i} to i8\n' for i in range(n))
    params=', '.join(f'i8 %a{i}' for i in range(n))
    assert 'define internal i8 @rt2(' in ll
    (d/(name+'_core.ll')).write_text(ll.split('define i32 @main()')[0]+f'''define i32 @kernel({args32}) {{
{casts}%result = call i8 @rt2({params})
%w = zext i8 %result to i32
ret i32 %w
}}
''')
    rs=re.sub(r'(?m)^    (requires|ensures).*\n','',fn)
    (d/(name+'.rs')).write_text(rs+'\n#[no_mangle]\npub extern "C" fn kernel('+','.join(f'a{i}:u32' for i in range(n))+')->u32{'+name+'('+','.join(f'a{i} as u8' for i in range(n))+') as u32}\n')
    (d/(name+'.c')).write_text('''#include <stdio.h>
#include <time.h>
extern unsigned kernel('''+('unsigned,unsigned' if n==2 else 'unsigned')+''');
int main(void){
    unsigned long long sum=0;
    for(unsigned i=0;i<'''+('64' if n==2 else '256')+''';i++){
        unsigned x='''+('kernel(i>>3,i&7), y=192+i' if n==2 else 'kernel(i), y=i<2?1:i<6?94:i==6?156:218')+''';
        if(x!=y)return 2;
    }
    struct timespec a,b;
    clock_gettime(CLOCK_MONOTONIC,&a);
    for(unsigned i=0;i<20000000;i++) sum+='''+('kernel((i>>3)&7,i&7)' if n==2 else 'kernel(i&255)')+''';
    clock_gettime(CLOCK_MONOTONIC,&b);
    printf("%llu %.5f\\n",sum,((b.tv_sec-a.tv_sec)*1e9+b.tv_nsec-a.tv_nsec)/20000000.);
}
''')
os.chdir(d)
with open('micro.csv','w') as f:
    w=csv.writer(f)
    w.writerow(['host','arch','function','frontend','checksum','median_ns_call','samples'])
    for arch in (['x86_64'] if linux else ['aarch64','x86_64']):
        cc=['gcc' if linux else 'clang','-O3']+([] if linux else ['-arch','arm64' if arch=='aarch64' else arch])
        for _,name,_,n in cases:
            bins=[]
            for lang in ['mir','rust']:
                obj=f'{name}_{arch}_{lang}.o'
                exe='./'+obj[:-2]
                if lang=='mir' and linux:obj=name+'_linux.o'
                elif lang=='mir':run(*cc,'-Wno-override-module','-c',name+'_core.ll','-o',obj)
                else:
                    obj=exe+'.a'
                    run('rustc','--edition=2021','--target',arch+('-unknown-linux-gnu' if linux else '-apple-darwin'),'-Copt-level=3','-Coverflow-checks=yes','--crate-type=staticlib','-Cpanic=abort',name+'.rs','-o',obj)
                run(*cc,name+'.c',obj,'-o',exe,*(['-ldl','-lpthread','-lm'] if linux else []))
                bins.append(exe)
            times={x:[] for x in bins}
            checks=set()
            for trial in range(10):
                for exe in (bins if trial%2 else bins[::-1]):
                    chk,ns=sp.check_output([exe],text=True).split()
                    checks.add(chk)
                    if trial: times[exe].append(float(ns))
            assert len(checks)==1
            for lang,exe in zip(['mir','rust'],bins):
                row=[platform.system(),arch,name,lang,next(iter(checks)),statistics.median(times[exe]),times[exe]]
                w.writerow(row);print(row[:-1],flush=True)
