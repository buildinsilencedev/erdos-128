"""Independent controls for the stated formulas, using exact rational arithmetic."""

from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def count_variation(adjacency, masses):
    n = len(masses)
    d = [sum(masses[z] * adjacency[x][z] for z in range(n)) for x in range(n)]
    c = [[sum(masses[z] * adjacency[x][z] * adjacency[y][z] for z in range(n))
          for y in range(n)] for x in range(n)]
    b = [[(1 - adjacency[x][y]) * (d[x] + d[y] - 2 * c[x][y])
          for y in range(n)] for x in range(n)]
    v = sum(masses[x] * masses[y] * masses[z] * b[x][y] * b[x][z]
            * (c[x][y] - c[x][z])**2 for x, y, z in product(range(n), repeat=3))
    return sum(w * deg for w, deg in zip(masses, d)), v


def minimum_half(adjacency, masses):
    """The objective is concave along each pairwise mass exchange."""
    n = len(masses)
    total = sum(masses)
    target = F(total, 2)
    edges = [(i, j) for i in range(n) for j in range(i) if adjacency[i][j]]
    best = None
    for mask in range(1 << n):
        full = [i for i in range(n) if mask & (1 << i)]
        taken = sum(masses[i] for i in full)
        if taken > target:
            continue
        objective = sum(masses[i] * masses[j] for i, j in edges
                        if mask & (1 << i) and mask & (1 << j))
        if taken == target:
            best = objective if best is None else min(best, objective)
            continue
        remainder = target - taken
        for i in range(n):
            if mask & (1 << i) or masses[i] < remainder:
                continue
            cost = objective + remainder * sum(masses[j] for j in full if adjacency[i][j])
            best = cost if best is None else min(best, cost)
    assert best is not None
    return F(best, total**2)


def graph_control(name, labels, adjacent, masses, expected):
    adjacency = [[int(adjacent(a, b)) for b in labels] for a in labels]
    n = len(labels)
    assert all(adjacency[i][i] == 0 for i in range(n))
    assert all(adjacency[i][j] == adjacency[j][i] for i, j in product(range(n), repeat=2))
    assert all(not (adjacency[i][j] * adjacency[j][k] * adjacency[k][i])
               for i, j, k in combinations(range(n), 3))
    total = sum(masses)
    density, variation = count_variation(adjacency, [F(m, total) for m in masses])
    beta = minimum_half(adjacency, masses)
    assert (density, variation, beta) == expected, (density, variation, beta)
    print(f"{name}: rho={density}, V={variation}, beta={beta}")


def spectral_control(name, masses, a, b):
    # Two constant blocks give eigenvalues 1, -1+t, and fourteen zeros.
    p = F(sum(masses[:8]), sum(masses))
    degree_a, degree_b = a*p+(1-p), p+b*(1-p)
    rho = p*degree_a+(1-p)*degree_b
    stationary_a = p*degree_a/rho
    tv = abs(stationary_a-p)
    t = a*p/degree_a + b*(1-p)/degree_b
    assert 0 < t <= F(1, 4)
    bound = rho*t / (2*(1+max(F(0), t-2*tv))**2)
    assert a+b <= 2

    def energy(x):
        return (a*x*x + 2*x*(F(1, 2)-x) + b*(F(1, 2)-x)**2)/2

    beta = min(energy(max(F(0), p-F(1, 2))), energy(min(p, F(1, 2))))
    assert beta <= bound
    print(f"{name}: rho={rho}, gamma=1, t={t}, TV={tv}, beta={beta}, bound={bound}")


def replay_variation_polynomial():
    # An edge (i,j) denotes the factor W(x_i,x_j).
    factors = (
        ((1, ()), (-1, ((0, 1),))),
        ((1, ((0, 3),)), (1, ((1, 3),)), (-2, ((0, 3), (1, 3)))),
        ((1, ()), (-1, ((0, 2),))),
        ((1, ((0, 4),)), (1, ((2, 4),)), (-2, ((0, 4), (2, 4)))),
        ((1, ((0, 5), (1, 5))), (-1, ((0, 5), (2, 5)))),
        ((1, ((0, 6), (1, 6))), (-1, ((0, 6), (2, 6)))),
    )
    terms = {}
    for choice in product(*factors):
        edges = tuple(sorted(edge for _, block in choice for edge in block))
        assert len(set(edges)) == len(edges)
        assert all(0 <= i < j < 7 for i, j in edges)
        coefficient = prod(value for value, _ in choice)
        terms[edges] = terms.get(edges, 0) + coefficient
    total = sum(abs(c) for c in terms.values())
    max_edges = max(map(len, terms))
    weighted_total = sum(abs(c) * len(edges) for edges, c in terms.items())
    assert (len(terms), total, max_edges, weighted_total) == (144, 256, 10, 2048)
    print("Variation polynomial: 144 simple terms, coefficient L1=256, "
          "max edges=10, counting-lemma coefficient=2048.")


def main():
    replay_variation_polynomial()
    spectral_control("Independent 16-class A", [4]+[1]*7+[2]+[1]*7, F(1, 32), F(1, 64))
    spectral_control("Independent 16-class B", [3]+[1]*7+[2, 2]+[1]*6, F(1, 8), F(0))
    graph_control("Balanced C5", range(5), lambda a, b: (a-b)%5 in (1, 4),
                  [1]*5, (F(2, 5), F(0), F(1, 50)))
    graph_control("Balanced Petersen", list(map(frozenset, combinations(range(5), 2))),
                  lambda a, b: a.isdisjoint(b), [1]*10, (F(3, 10), F(0), F(1, 50)))
    graph_control("Independently biased Clebsch", range(16),
                  lambda a, b: (a^b) in (1, 2, 4, 8, 15), [3]+[1]*15,
                  (F(25, 81), F(40, 531441), F(1, 108)))


if __name__ == "__main__":
    main()
