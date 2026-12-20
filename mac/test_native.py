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
        ('division','24 / 2','unsupported MIR value')]:
        src = d/(name+'.rt')
        src.write_text('fn main() -> u8 { '+body+' }')
        compile_program(src,d/name,error=reason)
