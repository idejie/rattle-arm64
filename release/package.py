"""Build the macOS archive after running mac/setup.sh from a clean checkout."""
from pathlib import Path
import hashlib
import json
import os
import shutil
import subprocess as sp
import tarfile
import tempfile

root = Path(__file__).resolve().parents[1]
up = root / 'upstream'
dest = root / 'build/dist'
dest.mkdir(exist_ok=True, parents=True)
target = root / 'build/dist-target'
name = 'rattle-arm64-v0.1.0-alpha.1-macos-arm64'
pin = '3237c1496bb7566637d2bacf51c67d8c984d4e56'
assert sp.check_output(['git', 'rev-parse', 'HEAD'], cwd=up, text=True).strip() == pin
assert not sp.check_output(['git', 'status', '--porcelain'], cwd=up)
env = os.environ.copy()
env.update(CARGO_TARGET_DIR=str(target), CARGO_PROFILE_DEV_STRIP='symbols',
           RUSTFLAGS=f'--remap-path-prefix={Path.home()}=/local --remap-path-prefix={root}=/src')
sp.run(['cargo', 'build', '--locked', '-p', 'antt', '-p', 'antt-core'], cwd=up/'antt', env=env, check=True)
meta = json.loads(sp.check_output(['cargo', 'metadata', '--locked', '--format-version', '1',
                                   '--filter-platform', 'aarch64-apple-darwin'], cwd=up/'antt', env=env))


def copy(src, path):
    path.parent.mkdir(parents=True, exist_ok=True)
    shutil.copy(src, path)


def notices(directory, output):
    for p in directory.rglob('*'):
        if p.is_file() and p.name.upper().startswith(('LICENSE', 'COPYRIGHT', 'NOTICE', 'COPYING')):
            copy(p, output / p.relative_to(directory))


with tempfile.TemporaryDirectory() as work:
    out = Path(work) / name
    for file in ['demo', 'rattle', 'README.md']:
        copy(root/'release'/file, out/file)
    for file in ['rattle', 'Lower.antt.in', 'backend.py', 'test_native.py',
                 'parse.py', 'slice_core.hpp', 'slices.py', 'test_slices.py',
                 'official.py', 'rtm.py', 'rtm_llvm.py', 'rtm_runtime.ll', 'test_rtm.py',
                 'test_generic.py', 'test_proof_export.py', 'verify_scalar.py']:
        copy(root/'mac'/file, out/'mac'/file)
    for p in (root/'mac/fixtures').glob('*/*'):
        if p.is_file() and (p.name == 'LICENSE' or p.name.endswith(('.rt', '.rtm', '.rtm.json'))):
            copy(p, out/p.relative_to(root))
    for p in (root/'mac/examples').glob('*.rt'):
        copy(p, out/'mac/examples'/p.name)
    for p in ['LICENSE', 'NOTICE', 'antt/LICENSE', 'antt/NOTICE.md', 'rattle/LICENSE', 'rattle/NOTICE',
              'rattle/reference/antt-project.json']:
        copy(up/p, out/'upstream'/p)
    notices(up/'antt/third_party', out/'upstream/antt/third_party')
    for pkg in meta['packages']:
        if pkg['source']:
            folder = out/'cargo-licenses'/(pkg['name']+'-'+pkg['version'])
            notices(Path(pkg['manifest_path']).parent, folder)
            assert folder.exists(), pkg['name']
    ref = up/'rattle/reference'
    pending = [ref]
    seen = set()
    while pending:
        project = pending.pop()
        if project in seen:
            continue
        seen.add(project)
        assert project.resolve().is_relative_to(up)
        directory = project/'src'
        mounts = json.loads((project/'antt-project.json').read_text()).get('mounts', {})
        pending.extend(Path(os.path.normpath(project/v)) for v in mounts.values())
        assert directory.is_dir(), directory
        manifest = directory.parent / "antt-project.json"
        copy(manifest, out/"upstream"/manifest.relative_to(up))
        for file in directory.rglob('*.antt'):
            assert file.resolve().is_relative_to(up)
            copy(file, out/'upstream'/file.relative_to(up))
    for tool in ['antt', 'antt-core']:
        copy(target/'debug'/tool, out/'upstream/antt/target/debug'/tool)
    for example in ['hello', 'branch', 'sum']:
        exe = out/'bin'/example
        sp.run([out/'rattle', 'build', out/f'mac/examples/{example}.rt', '-o', exe], check=True,
               env=dict(env, PYTHONDONTWRITEBYTECODE='1'))
    sp.run([out/'demo'], check=True)
    archive = dest/(name+'.tar.gz')
    with tarfile.open(archive, 'w:gz') as tar:
        for p in sorted(out.rglob('*')):
            if p.is_file():
                assert not p.is_symlink() and b'/Users/' not in p.read_bytes(), p
                if os.access(p, os.X_OK) and not p.read_bytes().startswith(b'#!'):
                    sp.run(['codesign', '--verify', '--strict', p], check=True)
                info = tar.gettarinfo(str(p), str(p.relative_to(work)))
                info.uid = info.gid = info.mtime = 0
                info.uname = info.gname = ''
                with p.open('rb') as stream:
                    tar.addfile(info, stream)
    digest = hashlib.sha256(archive.read_bytes()).hexdigest()
    (dest/'SHA256SUMS').write_text(f'{digest}  {archive.name}\n')
    print(archive, digest)
