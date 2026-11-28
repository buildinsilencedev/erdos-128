"""Independent exact replay of the two finite test families."""

from fractions import Fraction
from itertools import combinations


def verify(labels, edges, tests, unit, expected_test_count, expected_mean):
    assert len(tests) == expected_test_count
    weights = [
        {a: unit * numerator[a] for a in labels}
        for numerator in tests
    ]
    assert all(0 <= value <= 1 for test in weights for value in test.values())
    for test in weights:
        assert sum(test.values()) / len(labels) == Fraction(1, 2)
        energy = sum(test[a] * test[b] for a, b in edges) / len(labels) ** 2
        assert energy == Fraction(1, 50)
    assert all(
        sum(test[a] * test[b] for test in weights) / len(tests) == expected_mean
        for a, b in edges
    )
    return len(labels), len(edges), len(tests), expected_mean


def main():
    vertices = tuple(range(5))
    cycle_edges = [(a, b) for a, b in combinations(vertices, 2) if (a - b) % 5 in (1, 4)]
    pattern = (2, 0, 2, 1, 0)
    rotations = [{i: pattern[(i - t) % 5] for i in vertices} for t in vertices]
    cycle = verify(vertices, cycle_edges, rotations, Fraction(1, 2), 5, Fraction(1, 10))

    pairs = tuple(frozenset(pair) for pair in combinations(vertices, 2))
    petersen_edges = [(a, b) for a, b in combinations(pairs, 2) if a.isdisjoint(b)]
    stars = [
        {p: int(center in p or p == extra) for p in pairs}
        for center in vertices
        for extra in pairs
        if center not in extra
    ]
    assert all(sum(test[a] * test[b] for test in stars) == 4 for a, b in petersen_edges)
    petersen = verify(pairs, petersen_edges, stars, Fraction(1), 30, Fraction(2, 15))

    for name, result in (("C5", cycle), ("Petersen", petersen)):
        cells, edges, tests, mean = result
        print(f"{name}: {cells} cells, {edges} unordered edges, {tests} tests")
        print(f"  each mass 1/2, each unordered cost 1/50, mean per-edge product {mean}")


if __name__ == "__main__":
    main()
