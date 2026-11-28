"""Exact finite control for the weighted-ascent paper proof."""
from fractions import Fraction as F

EDGES = tuple((i, (i + 1) % 5) for i in range(5)) + ((0, 5), (5, 6))
N = 7
HALF = F(1, 2)


def energy(s):
    return sum((s[u] * s[v] for u, v in EDGES), F(0))


def degrees(s):
    d = [F(0)] * N
    for u, v in EDGES:
        d[u] += s[v]
        d[v] += s[u]
    return d


def corners(w):
    seen = set()
    for mask in range(1 << N):
        s = tuple(w[i] if mask & (1 << i) else F(0) for i in range(N))
        remaining = HALF - sum(s)
        if remaining == 0:
            seen.add(s)
        elif remaining > 0:
            for k in range(N):
                if not mask & (1 << k) and remaining <= w[k]:
                    seen.add(s[:k] + (remaining,) + s[k + 1:])
    for s in sorted(seen):
        assert sum(s) == HALF and all(0 <= x <= u for x, u in zip(s, w))
        yield s


def main():
    w = (F(19, 100),) * 5 + (F(1, 40),) * 2
    z = (F(0),) * 6 + (F(1),)
    t = F(1, 100)
    wt = tuple((1 + t) * u - t * v for u, v in zip(w, z))
    assert sum(w) == sum(wt) == sum(z) == 1 and min(wt) > 0
    base, perturbed = list(corners(w)), list(corners(wt))
    beta, beta_t = min(map(energy, base)), min(map(energy, perturbed))
    assert beta == F(557, 40000)
    assert beta_t == F(5964757, 400000000) > beta

    y = (F(19, 200),) * 5 + (F(1, 40), F(0))
    assert sum(y) == HALF and all(0 <= x <= u for x, u in zip(y, w))
    # The only neighbor of the tail tip is vertex 5, whose capacity is 1/40.
    assert set(v if u == 6 else u for u, v in EDGES if 6 in (u, v)) == {5}
    assert min(degrees(y)) == w[5] == F(1, 40) <= 4 * beta

    print(f"Original: {len(base)} distinct corners; beta = {beta}")
    print(f"Perturbed: {len(perturbed)} distinct corners; beta = {beta_t}")
    print("T = 1/40 by matching feasible and dual bounds. Exact replay passed.")


if __name__ == "__main__":
    main()
