#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
unset LEAN_PATH LEAN_SRC_PATH
sha256sum --quiet -c SHA256SUMS
printf 'Release manifest matches.\n'
lean --version | grep -F 'commit 11acb17ec6b07a8f9e9173e6845197929540936b'
test ! -e .lake/build || { echo 'Use a fresh extraction without .lake/build.' >&2; exit 1; }

architect_rev=d9013cc08bd2b5483e837368dfa4cc7ead92a5c2
mkdir -p .lake
if [[ -n "${LEAN_PACKAGES_DIR:-}" ]]; then
    test ! -e .lake/packages
    ln -s "$(cd -- "$LEAN_PACKAGES_DIR" && pwd -P)" .lake/packages
fi
if [[ ! -d .lake/packages/LeanArchitect ]]; then
    mkdir -p .lake/packages/LeanArchitect
    git -C .lake/packages/LeanArchitect init -q
    git -C .lake/packages/LeanArchitect fetch -q --depth 1 \
        https://github.com/hanwenzhu/LeanArchitect.git "$architect_rev"
    git -C .lake/packages/LeanArchitect checkout -q --detach FETCH_HEAD
fi
test "$(git -C .lake/packages/LeanArchitect rev-parse HEAD)" = "$architect_rev"
python3 -B extract_r2.py
python3 -B materialize_graphon.py
printf 'Pinned R2 input and generated proof match.\n'
printf 'Ported Graphon proof files match audited bytes.\n'
for name in incidence stability; do
    if [[ "$name" == incidence ]]; then expected=incidence.txt; else expected=stability-controls.txt; fi
    python3 -B "replay/replay_$name.py" | diff -u "replay/$expected" -
done
printf 'Exact graph and incidence replays passed.\n'

log=$(mktemp)
audit=$(mktemp)
trap 'rm -f -- "$log" "$audit"' EXIT
if ! lake build +StripFiniteStability > "$log" 2>&1; then
    cat "$log" >&2
    exit 1
fi
grep -F 'Build completed successfully' "$log"
if grep -Eq "declaration uses .sorry.|sorryAx" "$log"; then
    cat "$log" >&2
    exit 1
fi
python3 -B - <<'PY'
import json
from pathlib import Path
import subprocess

manifest = json.loads(Path("lake-manifest.json").read_text())
for package in manifest["packages"]:
    name = package["name"]
    path = Path(".lake/packages") / name
    expected = package.get("rev", "d9013cc08bd2b5483e837368dfa4cc7ead92a5c2")
    actual = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    tracked = subprocess.check_output(["git", "-C", str(path), "status", "--porcelain",
                                       "--untracked-files=no"], text=True)
    if actual != expected or tracked:
        raise SystemExit(f"Pinned source mismatch or tracked modifications in {name}")
print(f'Checked {len(manifest["packages"])} dependency revisions and tracked worktrees.')
PY
lake env lean Audit.lean | tee "$audit"
python3 -B - "$audit" <<'PY'
import re
import sys
from pathlib import Path

expected = re.findall(r'^#print axioms (\S+)', Path("Audit.lean").read_text(), re.M)
found = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path(sys.argv[1]).read_text())
if sorted(expected) != sorted(name for name, _ in found):
    raise SystemExit("Missing, duplicate, or unexpected axiom report")
allowed = {"propext", "Classical.choice", "Quot.sound"}
for name, deps in found:
    unexpected = {dep.strip() for dep in deps.split(",") if dep.strip()} - allowed
    if unexpected:
        raise SystemExit(f"{name} has unexpected axioms {sorted(unexpected)}")
print(f"Transitive axiom allowlist passed for {len(found)} declarations.")
PY
lake env lean -j 1 audit/Walk.lean
