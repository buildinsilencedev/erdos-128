#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
root=$PWD
sha256sum --quiet -c SHA256SUMS
stage=$(mktemp -d)
trap 'rm -rf "$stage"' EXIT
mkdir "$stage/bin"
ln -s "$(command -v python3)" "$stage/bin/python"
export PATH="$stage/bin:$PATH"
cd "$root/checkpoint"
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c Inputs.sha256
unzip -q Erdos128-Pressure-Replay.zip -d "$stage/pressure"
cmp Erdos128-Pressure.md "$stage/pressure/Erdos128-Pressure.md"
(cd "$stage/pressure"; sha256sum --quiet -c SHA256SUMS; python3 -I -B verify.py > ../pressure.log; cmp replay.log ../pressure.log)
unzip -q Erdos128-Exchange-Audit.zip -d "$stage"
cd "$stage/audit"
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c Inputs.sha256
bash symbolic.sh
unzip -q Erdos128-Exchange-Checks.zip -d "$stage/exchange"
cmp Erdos128-Exchange-Review.md "$stage/exchange/Erdos128-Exchange-Review.md"
(cd "$stage/exchange"; sha256sum --quiet -c SHA256SUMS; python3 -I -B verify.py > ../exchange.log; cmp replay.log ../exchange.log)
unzip -q Erdos128-Gate-Audit.zip -d "$stage"
cd "$stage/batch"
sha256sum --quiet -c SHA256SUMS
sha256sum --quiet -c Inputs.sha256
sha256sum --quiet -c C2/SHA256SUMS
sha256sum --quiet -c InsertionLaw.sha256
sha256sum --quiet -c ExcessPieces.sha256
unzip -q Erdos128-Astra63-Audit.zip -d "$stage"
unzip -q Erdos128-Gate-Replay.zip -d "$stage/gate"
cmp Erdos128-Gate-Review.md "$stage/gate/Erdos128-Gate-Review.md"
(cd "$stage/gate"; sha256sum --quiet -c SHA256SUMS; python3 -I -B verify.py > ../gate.log; cmp replay.log ../gate.log)
(cd "$stage/checkpoint"; sha256sum --quiet -c SHA256SUMS; cd C; sha256sum --quiet -c SHA256SUMS; sh replay.sh > "$stage/controls.log"; cmp replay.log "$stage/controls.log")
cp -r "$stage/batch/C2" "$stage/"
(cd "$stage/C2"; bash replay.sh > "$stage/extra.log"; cmp replay.log "$stage/extra.log")
python3 -I -B "$root/checkpoint/joint.py" "$stage/joint.json" > "$stage/joint.log"
cmp "$stage/joint.json" "$root/checkpoint/joint.json"
cmp "$stage/joint.log" "$root/checkpoint/logs/joint.log"
cp -r "$root/lean" "$stage/lean"
(cd "$stage/lean"; python3 -B audit5.py; cmp Audit.lean AuditExpected.txt; python3 -B audit5.py "$root/checkpoint/logs/final-axioms.log")
echo "All public exact replays, manifests and archived audit list passed."
