"""Evaluate the official Rattle file grammar on a local source file."""
import json
import os
from pathlib import Path
import subprocess
import sys
import tempfile

root = Path(__file__).resolve().parents[1]
tools = root / '.mac-tools'
grammar = root / 'upstream/rattle/reference/mounts/syntax'
antt = root / 'upstream/antt/target/debug/antt'
if len(sys.argv) != 2:
    sys.exit("usage: mac/parse.py SOURCE.rt")
source = Path(sys.argv[1]).read_bytes()
project = json.loads((grammar / 'antt-project.json').read_text())
project['name'] = 'MacParse'
project['mounts'] = {k: str((grammar / v).resolve()) for k,v in project['mounts'].items()}
with tempfile.TemporaryDirectory(dir=tools) as tmp:
    d = Path(tmp)
    (d/'src').mkdir()
    (d/'antt-project.json').write_text(json.dumps(project))
    (d/'src/Lib.antt').write_text('''from Rattle.syntax.specs.Grammar use file, body
from Rattle.syntax.specs.Ast use Ast, Sort
from std.Option use some, none
from std.List use [], ◌∷◌
from Prim.Native.Nat use ℕ, ◌*◌

abbrev valid : Ast Sort.declaration → ℕ
valid (Ast.function_item _ _ _ _ _ _ _ (some input)) =
    elim (body input) [ some _ ↦ 1 | none ↦ 0 ]
valid _ = 1

abbrev check_items : Ast (Sort.many Sort.item) → ℕ
check_items Ast.nil = 1
check_items (Ast.cons (Ast.declared _ _ _ decl) rest) = valid decl * check_items rest
check_items _ = 0

abbrev pub value : ℕ
value = elim (file [ %s ]) [ some items ↦ check_items items | none ↦ 0 ]
''' % ', '.join(map(str,source)))
    run = subprocess.run([antt,'nf','--whole','--step-limit','1000000000','src/Lib.antt','value'],
                         cwd=d, env=dict(os.environ,ANTT_CACHE_DIR=str(tools/'cache')),
                         stdout=subprocess.PIPE,text=True)
    if run.returncode or run.stdout.strip() not in ('0','1'):
        sys.exit('AnTT evaluation failed: '+run.stdout[:300])
    ok = run.stdout.strip() == '1'
    print('Rattle Grammar.file', 'accepted' if ok else 'rejected',sys.argv[1])
    sys.exit(0 if ok else 2)
