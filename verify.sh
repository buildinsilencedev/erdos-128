#!/usr/bin/env bash
set -euo pipefail
here=$(CDPATH= cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
cd "$here"
if test -f SHA256SUMS; then
  sha256sum --quiet -c SHA256SUMS
  echo "Archive manifest: OK"
fi
cp "$here"/{*.lean,extract_r2.py,lean-toolchain,lakefile.toml,lake-manifest.json} "$stage/"
cp -r "$here/clebsch" "$stage/"
if test -d "$here/.lake/packages"; then
  mkdir -p "$stage/.lake"
  ln -s "$(cd "$here/.lake/packages" && pwd -P)" "$stage/.lake/packages"
fi
cd "$stage"
python3 -B extract_r2.py
echo "Upstream R2 source SHA-256: OK"
python3 -B - <<'PY'
from pathlib import Path
import re
for p in [*Path('.').glob('*.lean'), *Path('clebsch').glob('*.lean')]:
    if re.search(r'\b(?:sorry|admit|sorryAx)\b|^\s*(?:axiom|constant)\s', p.read_text(), re.M):
        raise SystemExit(f"Source placeholder or axiom found in {p}")
PY
version=$(lean --version)
printf '%s\n' "$version"
case "$version" in
  'Lean (version 4.35.0-rc2,'*) ;;
  *) echo 'Unexpected Lean version' >&2; exit 1 ;;
esac
if ! lake build > build.raw 2>&1; then
  cat build.raw >&2
  exit 1
fi
grep -F 'Build completed successfully' build.raw
python3 -B - <<'PY'
import json
from pathlib import Path
import subprocess
manifest = json.loads(Path("lake-manifest.json").read_text())
packages = manifest["packages"]
mathlib = next(p for p in packages if p["name"] == "mathlib")
assert mathlib["rev"] == "065356127b1dc0016f66b7283ce0ce2c4055aa55"
for package in packages:
    path = Path(manifest["packagesDir"]) / package["name"]
    rev = subprocess.check_output(["git", "-C", str(path), "rev-parse", "HEAD"], text=True).strip()
    if rev != package["rev"]:
        raise SystemExit(f"Dependency revision mismatch: {package['name']}")
print(f"All {len(packages)} dependency revisions match the Lake manifest.")
print(f"Mathlib {mathlib['rev']}")
PY
lake env lean Audit.lean | tee axioms.txt
python3 -B - <<'PY'
import re
from pathlib import Path
expected = re.findall(r"^#print axioms (\S+)", Path("Audit.lean").read_text(), re.M)
seen = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", Path("axioms.txt").read_text())
assert sorted(expected) == sorted(name for name, _ in seen)
allowed = {"propext", "Classical.choice", "Quot.sound"}
assert all({a.strip() for a in axioms.split(",")} <= allowed for _, axioms in seen)
print(f"Transitive axiom allowlist: passed for all {len(seen)} declarations.")
PY
