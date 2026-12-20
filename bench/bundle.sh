#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"/..
python3 bench/report.py
python3 bench/final_report.py
for f in build/official/room-hd.ppm build/official/*-rattle.ppm; do
  ffmpeg -v error -y -i "$f" "${f%.ppm}.png"
done
python3 - <<'PY'
from pathlib import Path
import re, zipfile
for filename in ('build/official/report.md','build/bench/report.md'):
    path=Path(filename)
    for link in re.findall(r'\]\(([^)]+)\)',path.read_text()):
        if not link.startswith('https://'):
            assert (path.parent/link).exists(),link
with zipfile.ZipFile('build/rattle-results.zip','w',zipfile.ZIP_DEFLATED) as z:
    for pattern in ['bench/*','mac/*','mac/examples/*.rt','build/bench/micro/*.csv','build/bench/*/checks.json','build/bench/aarch64/*.png','build/bench/report.md','build/official/*.json','build/official/*.png','build/official/report.md','build/official/linux.log','build/official/official.log']:
        for path in sorted(Path('.').glob(pattern)):
            if path.is_file() and not path.name.startswith('.'):
                z.write(path)
    z.writestr('README.txt','Start with build/official/report.md. This archive includes reports, scripts, logs, images, and measurements. ELF binaries, raw scenes, and other build artifacts remain in the local workspace.')
with zipfile.ZipFile('build/rattle-results.zip') as z:
    assert z.testzip() is None
PY
