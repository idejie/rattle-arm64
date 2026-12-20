#!/bin/bash
# Read only. Check active workspace without forcing a full CFS scan.
set -eu
source "$(dirname "$0")/remote.sh"
ssh -o BatchMode=yes -o ConnectTimeout=10 "$RATTLE_SSH_HOST" "cd $RATTLE_REMOTE_DIR && bash -s" <<'REMOTE'
date
ps -p "$(cat pid)" -o pid,etime,state,args || echo "Build process has exited"
grep -E '^Stage |^syntax:|^MIR:|^Stages 4' linux.log |tail -10
tail -4 linux.log|cut -c1-180
cd upstream/rattle/build
if [ -d stage1/bootstrap.work ]; then
  total=$(wc -l <stage1/bootstrap.crates)
  cd stage1/bootstrap.work
  export MIR_TOTAL=$(awk '/^MIR:/{print $2}' ../../../../../linux.log|tail -1)
  python3 - "$total"  <<'PY'
import os,re,sys
items=os.listdir('.')
for label,pattern,total in [('Syntax',r'Syntax\d+_\w+',sum(f.endswith('.list') and f.startswith('Syntax') for f in items)),('Names',r'Crate_\w+',sys.argv[1]),('MIR',r'Mir\d+',os.getenv('MIR_TOTAL') or '?')]:
    print(label, sum(bool(re.fullmatch(pattern,f)) for f in items), '/',total)
rounds=sorted({s.split('_')[1] for s in items if re.fullmatch(r'_\d+_[a-z]+',s)})
if rounds:
    prefix='_'+rounds[-1]+'_'
    batches=[x for x in items if x.startswith(prefix)]
    print('Survey round',len(rounds),'current batches',sum('Survey'+x in items for x in batches),'/',len(batches))
    print('Items discovered',sum(1 for _ in open('seen')))
if 'Count' in items:
    print('Code pieces',sum(bool(re.fullmatch(r'Piece[0-9]+',f)) for f in items),'/',open('Count').read().strip())
PY
  wc -c errors
fi
ps -C antt,bootstrap,rattle,rustc -o etime,pcpu,rss,comm|head -6
REMOTE
