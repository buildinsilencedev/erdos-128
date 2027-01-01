#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
if [[ -f SHA256SUMS ]]; then sha256sum --quiet -c SHA256SUMS; fi
stage=$(mktemp -d)
echo "Clean stage $stage"
cp -r A B C *.lean *.py *.md lake* lean-toolchain "$stage/"
cd "$stage"
lean --version | tee version.log
grep -q 'Lean (version 4.35.0-rc2,' version.log
python3 -B - <<'PY'
import json
p=json.load(open('lake-manifest.json'))['packages']
assert next(d['rev'] for d in p if d['name']=='mathlib')=='065356127b1dc0016f66b7283ce0ce2c4055aa55'
PY
args=()
if [[ -n ${ASTRA_SOURCES:-} ]]; then
  python3 -B provenance.py "$ASTRA_SOURCES" | tee provenance.log
  python3 -B - "$ASTRA_SOURCES" <<'PY'
import sys,json,pathlib
root=pathlib.Path(sys.argv[1]).resolve()
p=json.load(open('lake-manifest.json'))
for d in p['packages']:
    path = root if d['name']=='mathlib' else root/'.lake/packages'/d['name']
    d.update(type='path',dir=str(path))
    for key in ('rev','url','inputRev','subDir'):d.pop(key,None)
json.dump(p,open('paths.json','w'))
PY
  args=(--packages=paths.json)
else
  lake exe cache get $(grep -h '^import Mathlib' A/*.lean B/*.lean *.lean | cut -d' ' -f2 | sort -u)
  python3 -B - <<'PY'
from pathlib import Path
import subprocess,json
for d in json.load(open('lake-manifest.json'))['packages']:
    p=Path('.lake/packages')/d['name']
    assert subprocess.check_output(['git','-C',str(p),'rev-parse','HEAD'],text=True).strip()==d['rev']
    print(d['name'],d['rev'])
PY
fi
lake "${args[@]}" build 2>&1 | tee build.log
lake "${args[@]}" env lean Audit.lean >axioms.log 2>&1 || { cat axioms.log; exit 1; }
python3 -B audit.py axioms.log
if grep -E 'warning:|error:' build.log axioms.log; then exit 1; fi
(cd C && sha256sum --quiet -c SHA256SUMS)
sh C/replay.sh >controls.log
cmp C/replay.log controls.log
echo 'Exact entry point and archived certificates reproduced byte for byte.'
