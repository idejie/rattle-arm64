"""Reassemble with different placement, padding, veneers and negative mutations."""
import hashlib
import json
from pathlib import Path
import subprocess
import sys
import tempfile

from arm_cfg import Image, closure, sorting, require
import rtm_arm_check
import rtm_sort_check


def rearrange(asm):
    prefix, rest = asm.split('_rattle_entry:', 1)
    entry, rest = rest.split('_sort:', 1)
    sort, suffix = rest.split('.subsections_via_symbols', 1)
    # Relocate the search loop, preserving both entry and fall-through.
    before, loop = entry.split('LBB0_20:', 1)
    loop, after = loop.split('LBB0_26:', 1)
    entry = before+'LBB0_26:'+after+'LBB0_20:'+loop+'\tb\tLBB0_26\n'
    entry = entry.replace('LBB0_21:', 'LBB0_21:\n\tb\tLsearch_body\nLsearch_body:')
    text = prefix+'\t.rept 16\n\tnop\n\t.endr\n_sort:'+sort+'_rattle_entry:'+entry
    padded = []
    for line in text.splitlines():
        if line.startswith('\t') and not line.startswith('\t.'):
            padded.append('\tnop')
        padded.append(line)
    return '\n'.join(padded)+'\n.subsections_via_symbols'+suffix


def assemble(source, asm, out):
    # Only a test sidecar. Preserve the original provenance and bind the new binary.
    report = json.loads(Path(str(source)+'.json').read_text())
    subprocess.run(['clang', '-arch', 'arm64', '-dynamiclib', '-x', 'assembler',
                    '-', '-o', out], input=asm, text=True, check=True)
    report.update(binary_sha256=hashlib.sha256(out.read_bytes()).hexdigest(),
                  test_reassembly=True, verified=False)
    Path(str(out)+'.json').write_text(json.dumps(report))


def test(source, work):
    old = Image(source)
    asm = rearrange(Path(str(source)+'.s').read_text())
    out = work/'relocated.dylib'
    assemble(source, asm, out)
    image = Image(out)
    require(image.symbols['_sort'] < image.symbols['_rattle_entry'], 'function order unchanged')
    c = closure(image)
    require(c.physical[c.at['search']] > c.physical[c.at['reverse']], 'loop was not moved')
    for recover in (closure, sorting):
        require(recover(old) == recover(image), 'control flow changed after relinking')
    rtm_arm_check.check(c)
    rtm_sort_check.main(out)
    from bob_native import load_native
    from check_composition import check
    check(load_native(out), out)
    for name, original, changed in [
        ('rotate', 'ror\tx9, x10, #32', 'ror\tx9, x10, #31'),
        ('branch', 'b.ne\tLBB0_21', 'b.ne\tLBB0_26'),
        ('store', 'lsr\tx12, x11, #1', 'str\tx11, [x19]\n\tlsr\tx12, x11, #1'),
        ('unknown', 'lsr\tx12, x11, #1', 'udf\t#0\n\tlsr\tx12, x11, #1')]:
        require(original in asm, 'missing mutation site')
        path = work/(name+'.dylib')
        assemble(source, asm.replace(original, changed, 1), path)
        try:
            rtm_arm_check.check(closure(Image(path)))
        except (ValueError, KeyError, StopIteration):
            print('Rejected', name)
        else:
            raise AssertionError('accepted '+name)


if __name__ == '__main__':
    with tempfile.TemporaryDirectory() as tmp:
        test(Path(sys.argv[1]), Path(tmp))
