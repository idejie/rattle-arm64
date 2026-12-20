"""Render the GitHub benchmark figure from the two archived Mac runs."""
import csv
import json
from pathlib import Path
from statistics import median
from xml.sax.saxutils import escape

folder = Path(__file__).resolve().parents[1] / 'docs/benchmarks'
series = [
    ('aarch64', 'mir', 'MIR · ARM64'),
    ('aarch64', 'rust', 'Rust · ARM64'),
    ('x86_64', 'mir', 'MIR · Rosetta'),
    ('x86_64', 'rust', 'Rust · Rosetta'),
]
values = {}
checks = {}
for run in (1, 2):
    with (folder / f'run-{run}.csv').open() as source:
        for row in csv.DictReader(source):
            fn = row['function']
            assert row['host'] == 'Darwin'
            assert checks.setdefault(fn, row['checksum']) == row['checksum']
            samples = json.loads(row['samples'])
            assert len(samples) == 9 and median(samples) == float(row['median_ns_call'])
            values[run, fn, row['arch'], row['frontend']] = median(samples)

svg = ['<svg xmlns="http://www.w3.org/2000/svg" width="1120" height="626" viewBox="0 0 1120 626">',
       '<title>Apple M5 Max • Median nanoseconds per call</title>',
       '<rect width="1120" height="626" fill="#101826" rx="20"/>',
       '<g font-family="Helvetica Neue, Arial, sans-serif">']
ink, muted, mint = '#f2f6ff', '#b0bfd4', '#57e4be'


def label(x, y, text, size=18, color=ink, weight=400, anchor='start'):
    svg.append(f'<text x="{x}" y="{y}" font-size="{size}" fill="{color}" '
               f'text-anchor="{anchor}" font-weight="{weight}">{escape(text)}</text>')


def bar(x, y, width, height, color, radius=3):
    svg.append(f'<rect x="{x}" y="{y}" width="{width:.2f}" height="{height}" rx="{radius}" fill="{color}"/>')


label(38, 46, 'APPLE M5 MAX    /    CPU BENCHMARK', 16, mint, 700)
label(38, 91, 'Time per function call', 36, ink, 700)
label(1080, 86, 'Median in ns   ·   Lower is better', 20, muted, 500, 'end')
bar(38, 116, 1044, 1, '#344358')
for run, x in [(1, 278), (2, 701)]:
    label(x, 153, f'Run {run}', 21, ink, 600)
    for tick in [0, 0.5, 1]:
        pos = x + tick * 234
        bar(pos, 191, 1, 352, '#2a374b')
        label(pos, 181, f'{tick:g}', 15, muted, 400, 'middle')
for fn, top in [('mod_rm', 180), ('flg', 371)]:
    label(38, top, fn, 24, ink, 700)
    for i, (arch, lang, name) in enumerate(series):
        color = [mint, '#96afff', '#69aaab', '#7d8ead'][i]
        y = top + 38 + i * 40
        label(38, y, name, 19, mint if not i else muted, 600 if not i else 400)
        for run, x in [(1, 278), (2, 701)]:
            value = values[run, fn, arch, lang]
            width = value * 234
            bar(x, y - 15, width, 16, color, 4)
            label(x + int(width) + 12, y, f'{value:.3f}', 19, ink, 500)
bar(38, 565, 1044, 1, '#344358')
label(38, 602, '9 rounds per run    /    20 million calls per round    /    Includes loop and call overhead', 18, muted)
svg.append('</g></svg>')
(folder / 'mac.svg').write_text('\n'.join(svg) + '\n')
