#!/usr/bin/env bash
set -euo pipefail
cd -- "$(dirname -- "${BASH_SOURCE[0]}")"
checkpoint=$PWD
stage=$(mktemp -d)
trap 'rm -rf -- "$stage"' EXIT
out=${1:-"$stage/reports"}
mkdir -p -- "$out"
out=$(cd -- "$out" && pwd)
unset LEAN_PATH LEAN_SRC_PATH
public_source="$checkpoint/../independence-strip"
sha256sum --quiet -c SHA256SUMS
(cd -- "$public_source" && sha256sum --quiet -c SHA256SUMS)
lean --version | grep -F 'commit 11acb17ec6b07a8f9e9173e6845197929540936b' | tee "$out/pins.txt"
public_build=${ERDOS128_RELEASE_BUILD:-}
if [[ -z "$public_build" ]]; then
    public_build="$stage/independence-strip"
    mkdir -p -- "$public_build"
    tar --exclude=.lake -C "$public_source" -cf - . | tar -xf - -C "$public_build"
    bash "$public_build/verify.sh" 2>&1 | tee "$out/release-verification.txt"
else
    public_build=$(cd -- "$public_build" && pwd)
    cmp "$public_source/lean-toolchain" "$public_build/lean-toolchain"
fi
pkgs=$(cd "$public_build/.lake/packages" && pwd -P)
python3 -I -B - "$public_source/lake-manifest.json" "$pkgs" <<'PY' | tee -a "$out/pins.txt"
import json
from pathlib import Path
import subprocess
import sys

manifest, packages = map(Path, sys.argv[1:])
for p in json.loads(manifest.read_text())["packages"]:
    repo = packages / p["name"]
    rev = p.get("rev", "d9013cc08bd2b5483e837368dfa4cc7ead92a5c2")
    actual = subprocess.check_output(["git", "-C", repo, "rev-parse", "HEAD"], text=True).strip()
    tracked = subprocess.check_output(["git", "-C", repo, "status", "--porcelain",
                                       "--untracked-files=no"], text=True)
    if rev != actual or tracked:
        raise SystemExit(f"Dependency pin or tracked tree differs for {repo.name}")
    print(f"{repo.name} {actual}")
mathlib = "065356127b1dc0016f66b7283ce0ce2c4055aa55"
assert any(p["name"] == "mathlib" and p["rev"] == mathlib
           for p in json.loads(manifest.read_text())["packages"])
PY
python3 -I -B "$checkpoint/replay-controls.py" | tee "$out/replay-controls.txt" | diff -u "$checkpoint/replay-controls.txt" -
mkdir -p "$stage/spectral-olean"
export LEAN_PATH="$stage/spectral-olean:$public_build/.lake/build/lib/lean:$(printf '%s:' "$pkgs"/*/.lake/build/lib/lean)"
compile() {
    local dir=$1 module=$2
    printf 'Checking %s\n' "$module"
    if grep -En '\b(sorry|admit|sorryAx)\b|^[[:space:]]*(axiom|constant)[[:space:]]' "$dir/$module.lean"; then
        exit 1
    fi
    (cd "$dir" && lean -j 1 -o "$stage/spectral-olean/$module.olean" "$module.lean") \
        2>&1 | tee "$out/$module-build.txt"
}
for module in SpectralCore SpectralProjection FloorTransferAuditCore FiniteGraphonTransfer; do
    compile "$checkpoint" "$module"
done
for module in L2Walk NormalizedGraphon HilbertKernel KernelCompact WalkForms BottomSpectrum \
              SignRounding SpectralRounding FiniteSpectral AEGraphon; do
    compile "$checkpoint" "$module"
done
lean -j 1 SpectralAudit.lean 2>&1 | tee "$out/SpectralAudit.txt"
python3 -I -B - "$out" <<'PY' | tee "$out/axiom-allowlist.txt"
import pathlib
import re
import sys

out = pathlib.Path(sys.argv[1])
allowed = {"propext", "Classical.choice", "Quot.sound"}
expected = re.findall(r"^#print axioms (\S+)", pathlib.Path("SpectralAudit.lean").read_text(), re.M)
log = (out / "SpectralAudit.txt").read_text()
matches = re.findall(r"'([^']+)' depends on axioms: \[([^\]]*)\]", log)
matches += [(n, "") for n in re.findall(r"'([^']+)' does not depend on any axioms", log)]
assert sorted(expected) == sorted(n for n, _ in matches), "Missing or duplicate audit declarations"
for n, axioms in matches:
    unexpected = {a.strip() for a in axioms.split(",") if a.strip()} - allowed
    assert not unexpected, (n, unexpected)
print(f"Transitive axiom allowlist passed for {len(matches)} declarations.")
PY
printf 'Pinned spectral build and exact control replay passed.\n'
