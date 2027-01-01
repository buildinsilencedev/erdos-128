#!/bin/bash
set -euo pipefail
src=$(cd "$(dirname "$0")" && pwd)
cd "$1"
args=()
if test -f paths.json; then args=(--packages=paths.json); fi
cp "$src"/supplement/* .
python3 -B audit5.py
cmp Audit.lean AuditExpected.txt
sed -i 's/"Tuple"\]/"Tuple","Fields"]/' lakefile.toml
lake "${args[@]}" build 2>&1 | tee final-build.log
lake "${args[@]}" env lean Audit.lean > final-axioms.log 2>&1
python3 -B audit5.py final-axioms.log
if grep -E 'warning:|error:' final-build.log final-axioms.log; then exit 1; fi
python3 -I -B "$src/joint.py" joint.json > joint.log
cmp joint.json "$src/joint.json"
cmp joint.log "$src/logs/joint.log"
echo "Supplement and joint controls passed."
