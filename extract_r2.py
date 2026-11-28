"""Lift R2's local induction to an exported lemma without assuming its conclusion."""
from pathlib import Path
from hashlib import sha256
import subprocess

URL = ("https://raw.githubusercontent.com/GuillaumeBAUD-coder/open-math-agents/"
       "756a9d39895133cf0342809e9804355a66a91378/"
       "reductions/Erdos128.erdos_128.R2.lean")
source = Path("R2.pinned.source")
if not source.exists():
    data = subprocess.check_output(["curl", "--fail", "--silent", "--show-error",
                                    "--location", "--max-time", "60", URL])
else:
    data = source.read_bytes()

raw = data
if sha256(raw).hexdigest() != "776e68e99d5915d527f10b90283accbb20074384f1a9b53701e3bf6c76a57598":
    raise SystemExit("R2 source SHA-256 mismatch")
lines = raw.decode().splitlines(keepends=True)
def take(a,b):
    return ''.join(lines[a-1:b])
header = """import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Clique
import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

namespace OMA.R_Erdos128_erdos_128_R2
open Finset SimpleGraph

-- Upstream R2 credits @iskamag. See NOTICES.md for the pinned source.

"""
sig = take(1459,1462).replace("eight_hundred_mul_edges_gt","hereditary_potential")
goal = "    let n := Fintype.card V\n    let k := n / 2\n" + take(1471,1474).replace("  have hind : ", "    ").removesuffix("by\n")+"by\n"
body = take(1464,1469)+take(1471,1619)+"  exact hind\n"
code = header + take(97,209) + take(369,386) + take(744,794) + take(1040,1455)
code += sig+goal+body
code += take(4712,5147)
code += "\nend OMA.R_Erdos128_erdos_128_R2\n"
Path("R2Hereditary.lean").write_text(code)
