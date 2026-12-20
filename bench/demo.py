"""Build, check, and illustrate a real MIR replay. Run on Apple Silicon with Pillow."""
from functools import lru_cache
from pathlib import Path
from tempfile import TemporaryDirectory
import subprocess as sp
from PIL import Image, ImageDraw, ImageFont

root = Path(__file__).resolve().parents[1]
compiler = root / 'mac/rattle'
source = 'fn main() -> u8 { 9 * 7 }'
with TemporaryDirectory() as tmp:
    src = Path(tmp) / 'demo.rt'
    mir = src.with_suffix('.mir')
    src.write_text(source)
    sp.run([compiler, 'lower', src, '-o', mir], check=True)
    src.unlink()
    original = mir.read_text()
    assert 'RattleLanguage.Syntax.mul' in original and 'RattleLanguage.Syntax.u8) 7)' in original
    assert original.count('u8) 9)') == 1
    results = []
    for n in (9, 11):
        mir.write_text(original.replace('u8) 9)', f'u8) {n})'))
        exe = src.with_name(f'run{n}')
        sp.run([compiler, 'link', mir, '-o', exe], check=True)
        assert sp.check_output(['lipo', '-archs', exe]).strip() == b'arm64'
        assert 'mul i16' in exe.with_suffix('.ll').read_text()
        if n == 9:
            lines = [line.split(';')[0].strip().replace('\t', '   ')
                     for line in exe.with_suffix('.s').read_text().splitlines()]
            end = next(i for i, line in enumerate(lines) if line.startswith('mul '))
            assembly = lines[end-2:end+1]
        results.append(sp.run([exe]).returncode)
    assert results == [63, 77]

mint, blue, muted, ink = '#57e4be', '#96afff', '#b0bfd4', '#f2f6ff'
bg, panel, line = '#101826', '#182537', '#34465d'
steps = [
    ('Lower the source to MIR', 'demo.rt', ['fn main() -> u8 {', '    9 * 7', '}'], '9 × 7', 'SOURCE', 'Save the reference frontend output to demo.mir.'),
    ('Link without the source', 'demo.mir   /   excerpt', ['RattleLanguage.Syntax.u8) 9)', 'RattleLanguage.Syntax.u8) 7)', 'RattleLanguage.Syntax.mul'], 'MIR', 'SOURCE REMOVED', 'Delete demo.rt. The linker reads only the saved MIR.'),
    ('Run the ARM64 executable', 'run9.s   /   excerpt', assembly, str(results[0]), 'EXIT STATUS', 'The program returns 9 × 7 through the process exit status.'),
    ('Change one MIR constant', 'demo.mir   /   diff', ['−  RattleLanguage.Syntax.u8) 9)', '+  RattleLanguage.Syntax.u8) 11)', '   RattleLanguage.Syntax.u8) 7)'], '9 → 11', 'MIR EDIT', 'Keep the second operand and the multiplication unchanged.'),
    ('Relink and run again', 'Terminal', ['$ ./mac/rattle link demo.mir -o run11', '$ ./run11', '$ echo $?'], str(results[1]), 'EXIT STATUS', 'The new executable returns 11 × 7. The source file is still absent.'),
]


@lru_cache(None)
def font(size, style):
    name, index = {'bold': ('Avenir Next', 0), 'body': ('Avenir Next', 5), 'mono': ('Menlo', 0)}[style]
    return ImageFont.truetype('/System/Library/Fonts/' + name + '.ttc', size * 2, index=index)


def frame(i, t):
    im = Image.new('RGB', (2240, 880), bg)
    d = ImageDraw.Draw(im)

    def text(x, y, s, size, color=ink, style='body', anchor='lm'):
        d.text((2*x, 2*y), s, fill=color, font=font(size, style), anchor=anchor)

    def box(x, y, w, h, c, r=0):
        d.rounded_rectangle((2*x, 2*y, 2*(x+w), 2*(y+h)), 2*r, fill=c)

    title, file, code, value, tag, note = steps[i]
    text(38, 36, 'RATTLE    /    APPLE SILICON', 17, mint, 'bold')
    text(1082, 36, f'0{i+1}   /   05', 18, muted, 'mono', 'rm')
    text(38, 92, title, 36, ink, 'bold')
    box(38, 141, 673, 203, panel, 14)
    text(62, 171, file, 19, blue, 'mono')
    box(60, 192, 626, 1, line)
    for j, row in enumerate(code):
        y = 226 + j*42
        color = (['#ff989c', mint, muted] if i == 3 else [ink, mint, ink])[j]
        if i == 2:
            color = mint if j == 2 else ink
        if i == 0 or t > j * .09:
            text(64, y, row, 23, color, 'mono')
    for k in range(3):
        x = 726 + 32*k
        box(x, 241, 30, 2, line)
        box(x, 237, 10, 10, mint if int(t*10)%3 == k else line, 5)
    box(822, 141, 260, 203, '#133338', 14)
    for dx in range(8):
        for y in [134, 344]:
            box(850 + dx*28, y, 9, 7, '#377471', 2)
    text(952, 191, tag, 17, mint, 'bold', 'mm')
    if i == 0 or t > .22:
        text(952, 260, value, 68 if value.isnumeric() else 50, ink, 'mono' if i == 3 else 'bold', 'mm')
    else:
        text(952, 260, '···', 56, mint, 'bold', 'mm')
    text(38, 383, note, 22, muted)
    for j in range(5):
        x = 38 + j*212
        box(x, 419, 196, 5, line, 2)
        if j <= i:
            box(x, 419, int(196*(t if j == i else 1)), 5, mint, 2)
    return im.resize((1120, 440), Image.Resampling.LANCZOS)


frames = [frame(i, (j+1)/24) for i in range(5) for j in range(24)]
frames[0].save(root/'docs/mir-replay.gif', save_all=True, append_images=frames[1:],
               duration=110, loop=0, optimize=True)
