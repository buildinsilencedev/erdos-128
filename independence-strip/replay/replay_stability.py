"""Exact finite checks for the label correspondence and stability thresholds."""

from fractions import Fraction as Q
from itertools import combinations

index = tuple(range(5))
pairs = tuple(combinations(index, 2))

cycle = lambda a, b: (a - b) % 5 in (1, 4)
petersen = lambda a, b: not set(a) & set(b)

for vertices, adjacent in ((index, cycle), (pairs, petersen)):
    assert all(not adjacent(v, v) for v in vertices)
    distances = [
        sum(adjacent(a, k) != adjacent(b, k) for k in vertices)
        for a, b in combinations(vertices, 2)
    ]
    assert Q(min(distances), len(vertices)) == Q(2, 5)

generators = (1, 2, 4, 8, 15)
codes = {p: generators[p[0]] ^ generators[p[1]] for p in pairs}
assert len(set(codes.values())) == len(pairs)
for a in pairs:
    for b in pairs:
        assert (codes[a] ^ codes[b] in generators) == petersen(a, b)
print("Both normalized minimum row separations = 2/5. Petersen core encoding verified.")

cycle_cut = Q(1, 10000000)
assert 8 * 10 * cycle_cut * 36 <= Q(1, 2500)
eta_p = Q(1, 24186470400)
assert 60 * (eta_p / 60) == eta_p
assert 200 * eta_p / 60 < Q(1, 100)
print("Exact cycle and Petersen cut-to-edit thresholds verified.")

# Explicit ordinary halves in both parities of near-balanced cycle models.
for sizes in ((100, 100, 100, 100, 100), (101, 100, 100, 100, 100)):
    n = sum(sizes)
    q = n // 2
    counts = (sizes[0], 0, sizes[2], q - sizes[0] - sizes[2], 0)
    assert all(0 <= count <= size for count, size in zip(counts, sizes))
    assert sum(counts) == q
    cost = sum(counts[i] * counts[j] for i, j in combinations(index, 2) if cycle(i, j))
    assert cost <= n * n // 50
    print(f"C5 floor-half control n={n}, size={q}, edges={cost}, budget={n*n//50}.")
