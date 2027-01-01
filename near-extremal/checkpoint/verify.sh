#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
if test -f SHA256SUMS; then sha256sum --quiet -c SHA256SUMS; fi
test -z "${PYTHONOPTIMIZE:-}"
sha256sum -c Inputs.sha256
src=$PWD
stage=$(mktemp -d)
echo "Clean stage $stage"
unzip -q Erdos128-Pressure-Replay.zip -d "$stage/pressure"
cmp Erdos128-Pressure.md "$stage/pressure/Erdos128-Pressure.md"
(cd "$stage/pressure"; sha256sum --quiet -c SHA256SUMS; python3 -I -B verify.py > ../pressure.log; cmp replay.log ../pressure.log)
unzip -q Erdos128-Exchange-Audit.zip -d "$stage"
cd "$stage/audit"
sha256sum --quiet -c SHA256SUMS
bash symbolic.sh
sha256sum -c Inputs.sha256
root=$PWD
unzip -q Erdos128-Exchange-Checks.zip -d "$stage/new"
cmp Erdos128-Exchange-Review.md "$stage/new/Erdos128-Exchange-Review.md"
(cd "$stage/new"; sha256sum -c SHA256SUMS; python3 -I -B verify.py > ../exchange.log; cmp replay.log ../exchange.log)
unzip -q Erdos128-Gate-Audit.zip -d "$stage"
cd "$stage/batch"
sha256sum --quiet -c SHA256SUMS
sha256sum -c Inputs.sha256
sha256sum --quiet -c C2/SHA256SUMS
sha256sum --quiet -c InsertionLaw.sha256
sha256sum --quiet -c ExcessPieces.sha256
unzip -q Erdos128-Astra63-Audit.zip -d "$stage"
unzip -q Erdos128-Gate-Replay.zip -d "$stage/replay"
cmp Erdos128-Gate-Review.md "$stage/replay/Erdos128-Gate-Review.md"
cp -r C2 *.lean AuditExpected.txt audit2.py lakefile.toml "$stage/"
(cd "$stage/checkpoint" && sha256sum --quiet -c SHA256SUMS)
cp -r "$stage"/checkpoint/{A,B,C,Bridge.lean,Quota.lean,Columns.lean,Corners.lean,Exchange.lean,FiniteLP.lean,lean-toolchain,lake-manifest.json,provenance.py,erdos128*} "$stage/"
cd "$stage"
python3 -B audit2.py
cmp Audit.lean AuditExpected.txt
cp "$root"/{*.lean,lakefile.toml,audit3.py,AuditExpected.txt} .
python3 -B audit3.py
cmp Audit.lean AuditExpected.txt
cp "$src"/{*.lean,lakefile.toml,audit4.py,AuditExpected.txt} .
python3 -B audit4.py
cmp Audit.lean AuditExpected.txt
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
python3 -B audit4.py axioms.log
if grep -E 'warning:|error:' build.log axioms.log; then exit 1; fi
for d in audit batch checkpoint; do (cd "$d"; sha256sum --quiet -c SHA256SUMS); done
echo 'Combined audit passed.'
