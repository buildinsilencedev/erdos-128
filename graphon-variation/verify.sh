#!/usr/bin/env bash
set -euo pipefail
root=$(cd -- "$(dirname -- "$0")" && pwd)
reports=$1
mkdir -p -- "$reports"
reports=$(cd -- "$reports" && pwd)
test -z "$(ls -A "$reports")"
fresh=$(mktemp -d)
trap 'rm -rf -- "$fresh"' EXIT
cp "$root/"*.lean "$root/"{lean-toolchain,lakefile.toml,lake-manifest.json} "$fresh/"
mkdir -- "$fresh/.lake"
if [[ -n "${VARIATION_PACKAGES:-}" ]]; then
    ln -s "$(cd -- "$VARIATION_PACKAGES" && pwd)" "$fresh/.lake/packages"
else
    bash "$root/fetch-dependencies.sh" "$fresh/.lake/packages"
fi
cd -- "$fresh"
lean --version | tee "$reports/toolchain.txt"
grep -Fq 'version 4.35.0-rc2,' "$reports/toolchain.txt"
grep -Fq 'commit 11acb17ec6b07a8f9e9173e6845197929540936b,' "$reports/toolchain.txt"
check_pins() {
    while IFS=$'\t' read -r name url revision; do
        checkout=".lake/packages/$name"
        test "$(git -C "$checkout" rev-parse HEAD)" = "$revision"
        test -z "$(git -C "$checkout" status --porcelain --untracked-files=no)"
        printf '%s %s\n' "$name" "$revision"
    done < "$root/dependency-pins.tsv"
}
check_pins | tee "$reports/dependencies.txt"
cmp "$root/verified-dependencies.txt" "$reports/dependencies.txt"
if [[ "${VARIATION_MATHLIB_CACHE:-0}" = 1 ]]; then
    lake exe cache get
fi
lake --no-ansi build +Derivative 2>&1 | tee "$reports/build.txt"
check_pins > "$reports/dependencies-after.txt"
cmp "$reports/dependencies.txt" "$reports/dependencies-after.txt"
if grep -Eq "declaration uses 'sorry'|sorryAx" "$reports/build.txt"; then exit 1; fi
lake env lean Audit.lean 2>&1 | tee "$reports/axioms.txt"
python3 -I - "$reports/axioms.txt" <<'PY'
import re
import sys
from pathlib import Path

audit = Path(sys.argv[1]).read_text(encoding="utf-8")
source = Path("Audit.lean").read_text(encoding="utf-8")
expected = set(re.findall(r"^#print axioms (\S+)", source, re.M))
seen = set()
allow = {"propext", "Classical.choice", "Quot.sound"}
for name, ax in re.findall(r"'([^']+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)", audit):
    assert name not in seen, name
    seen.add(name)
    assert not (set(ax.split(", ")) - {""} - allow), (name, ax)
assert len(expected) == 39 and expected == seen, (expected - seen, seen - expected)
print("39 transitive axiom checks passed")
PY
cmp "$root/axioms.txt" "$reports/axioms.txt"
for control in z13 cycle; do
    python3 -I -B "$root/replay-$control.py" | tee "$reports/replay-$control.txt"
    cmp "$root/replay-$control.txt" "$reports/replay-$control.txt"
done
