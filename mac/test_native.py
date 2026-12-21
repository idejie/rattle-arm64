"""End-to-end checks. No Rust compiler is used in this suite."""
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess
import signal

here = Path(__file__).resolve().parent


def compile_program(source, out, command='build', error=None):
    proc = subprocess.run([here/'rattle', command, source, '-o', out],
                          text=True, capture_output=True, timeout=60)
    if error:
        assert proc.returncode and error in proc.stderr and not out.exists(), proc
        print('Rejected:', source.name, proc.stderr.strip().splitlines()[-1])
        return
    assert proc.returncode == 0, proc.stderr
    if command != 'lower':
        assert subprocess.check_output(['lipo','-archs',out]).strip() == b'arm64'


def run(exe, expected):
    status = subprocess.run([exe], timeout=4).returncode
    assert status == expected, (exe, status, expected)
    print(exe.name, 'arm64 exit', status)


with TemporaryDirectory() as work:
    d = Path(work)
    for name, expected in [('hello',42),('branch',81),('sum',55)]:
        compile_program(here/'examples'/f'{name}.rt', d/name)
        run(d/name, expected)
    raw = (d/'hello.mir').read_text()
    assert 'Syntax.mul' in raw and 'mul i16' in (d/'hello.ll').read_text()
    src = d/'changed.rt'
    src.write_text('fn main() -> u8 { 9 * 7 }')
    compile_program(src, d/'changed.mir', 'lower')
    src.unlink()
    compile_program(d/'changed.mir', d/'changed', 'link')
    run(d/'changed', 63)
    # Only mutate the MIR, independent of the source or frontend.
    changed = (d/'changed.mir').read_text()
    assert changed.count('u8) 9)') == 1
    (d/'changed.mir').write_text(changed.replace('u8) 9)', 'u8) 11)'))
    compile_program(d/'changed.mir', d/'replay', 'link')
    run(d/'replay', 77)
    src.write_text('fn main() -> u8 { 255 - 0 }')
    compile_program(src,d/'boundary')
    run(d/'boundary',255)
    src.write_text('fn main() -> u8 { 255 + 1 }')
    compile_program(src,d/'overflow')
    run(d/'overflow',-signal.SIGTRAP)
    for name, body, reason in [
        ('syntax','let = ;','reference frontend: failure'),
        ('type','true','reference frontend: failure'),
        ('float','let x: f64 = 1.0; 42','unsupported MIR statement')]:
        src = d/(name+'.rt')
        src.write_text('fn main() -> u8 { '+body+' }')
        compile_program(src,d/name,error=reason)

    for name, body, expected in [
        ('division', '24 / 2', 12),
        ('wide', 'let n: u64 = 18446744073709551615; ((n / 4294967296) % 256) as u8', 255),
        ('cast', 'let n: u16 = 65535; ((n as u32) as u64) as u8', 255),
        ('cmp', 'let x: u32 = 4294967295; if x > 2147483648 { 9 } else { 2 }', 9),
        ('divzero', 'let d: u64 = 0; (1 / d) as u8', -signal.SIGTRAP),
        ('remzero', 'let d: u32 = 0; (9 % d) as u8', -signal.SIGTRAP),
        ('add64', 'let n: u64 = 18446744073709551615; (n + 1) as u8', -signal.SIGTRAP),
        ('mul64', 'let n: u64 = 4294967296; (n * n) as u8', -signal.SIGTRAP),
        ('sub32', 'let n: u32 = 0; (n - 1) as u8', -signal.SIGTRAP),
    ]:
        src.write_text('fn main() -> u8 { ' + body + ' }')
        compile_program(src, d/name)
        run(d/name, expected)
        subprocess.run([here/'rattle', 'link', '-O3', d/(name+'.mir'), '-o', d/name],
                       check=True, capture_output=True, timeout=60)
        run(d/name, expected)

    for name, program, expected in [
        ('struct', """
            struct Triangle { a: u32, b: u32, c: u32 }
            fn valid(t: Triangle, n: u32) -> bool {
                if t.a >= n || t.b >= n { return false; }
                t.c < n
            }
            fn main() -> u8 {
                if !valid(Triangle { a: 0, b: 3, c: 2 }, 3) { 41 } else { 0 }
            }
        """, 41),
        ('tuple', """
            fn swap(x: (u32, u8)) -> (u8, u32) { (x.1, x.0) }
            fn main() -> u8 {
                let mut pair = (swap((123, 17)), true);
                pair.0.1 = 25;
                if pair.1 { pair.0.0 + (pair.0.1 as u8) } else { 0 }
            }
        """, 42),
        ('callback', """
            fn get(i: usize) -> u64 { (i + 5) as u64 }
            fn apply(f: fn(usize) -> u64, i: usize) -> u64 { f(i) }
            fn main() -> u8 { apply(get, 37) as u8 }
        """, 42),
    ]:
        src.write_text(program)
        compile_program(src, d/name)
        run(d/name, expected)
        subprocess.run([here/'rattle', 'link', '-O3', d/(name+'.mir'), '-o', d/name],
                       check=True, capture_output=True, timeout=60)
        run(d/name, expected)
