#!/usr/bin/env bash
set -euo pipefail

cd -- "$(dirname -- "$0")"
lean_version=$(lean --version)
case "$lean_version" in
  "Lean (version 4.35.0-rc2,"*) printf '%s\n' "$lean_version" ;;
  *) printf 'Unexpected toolchain: %s\n' "$lean_version" >&2; exit 1 ;;
esac
sha256sum -c <<'CHECKSUMS'
19010a591764a288541cd8b23035b5d037e19bd3c0e2f8ba62064fc785632651  replay.py
55dd4f4423ca4376471909060be5e842d7a3facce47fc63b0b981bdac989be1c  clebsch/MassTransfer.lean
CHECKSUMS

lake exe cache get Mathlib.Tactic Mathlib.Analysis.Convex.Topology \
  Mathlib.Analysis.LocallyConvex.Separation Mathlib.Combinatorics.SimpleGraph.DegreeSum
lake build

audit=$(mktemp)
trap 'rm -f -- "$audit"' EXIT
lake env lean Audit.lean | tee "$audit"
python3 - "$audit" <<'PY'
import re
import sys
from pathlib import Path

expected_names = {
    "energy_eq_unordered",
    "ascent_of_certificate",
    "primal_dual",
    "ascent_of_optimal_dual",
    "ascent_of_primal_bound",
    "covering_half_of_local_max",
}
matches = re.findall(
    r"^'Erdos128\.WeightedAscent\.(\w+)' depends on axioms: \[([^\]]*)\]$",
    Path(sys.argv[1]).read_text(),
    re.MULTILINE,
)
assert {name for name, _ in matches} == expected_names
assert len(matches) == len(expected_names)
for name, axioms in matches:
    assert set(axioms.split(", ")) == {"propext", "Classical.choice", "Quot.sound"}, (name, axioms)
PY

replay=$(python3 replay.py)
test "$replay" = "$(python3 replay.py)"
test "$replay" = "$(cat <<'EXPECTED'
Original: 120 distinct corners; beta = 557/40000
Perturbed: 120 distinct corners; beta = 5964757/400000000
T = 1/40 by matching feasible and dual bounds. Exact replay passed.
EXPECTED
)"
printf '%s\n' "$replay"
