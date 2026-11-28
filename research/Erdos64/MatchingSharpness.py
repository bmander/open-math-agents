"""Verify examples attaining the two bounds in Left to Solve PR 23343.

Run with Python 3, with no dependencies. The graph has two copies of X and
edges from left x to right x, p(x), and q(x). The index-two example uses
X = (Z/3)^2 × Z/5, with p a translation and q swapping coordinates as it
advances the last coordinate. The index-three example uses
X = (Z/5)^3 × Z/14, with p a rotation and advance, and q the inverse of p
followed by translation in the first coordinate.

Write R for cyclic rotation. Each group element acts by
(y,h) ↦ (delta + R^shift y, h + shift), with the two components reduced
modulo m and k. The generated group contains every translation in the first
coordinates: conjugate p by q in the first example, or qp by p in the second.
Its abelian normal subgroup with trivial rotation has index d. Its order is
m^d times lcm(d,k), and the kth power of the rotating generator fixes the
origin and acts nontrivially. Thus these are transitive, nonfree actions.

A simple cycle spells a cyclic sequence of matching labels in which neighboring
labels differ. The program enumerates all such sequences for each shorter
dyadic length. It groups sequences by their composed permutation and tests
for fixed points on the actual finite coordinates. It then verifies a simple
cycle at the claimed bound by checking its vertices directly.
"""
from collections import Counter
from itertools import product


def rotate(vector, shift):
    offset = shift % len(vector)
    return vector[-offset:] + vector[:-offset]


def compose(left, right):
    u, i = left
    v, j = right
    return tuple(x + y for x, y in zip(u, rotate(v, i))), i + j


def inverse(element):
    v, j = element
    return tuple(-x for x in rotate(v, -j)), -j


def apply(element, point, m, k):
    v, shift = element
    y, h = point
    return tuple((a + b) % m for a, b in zip(v, rotate(y, shift))), (h + shift) % k


def word_counts(generators, n):
    identity = generators[0]
    states = {(identity, None, None): 1}
    for i in range(n):
        moves = tuple(map(inverse, generators)) if i % 2 else generators
        following = Counter()
        for (g, first, last), count in states.items():
            for color, move in enumerate(moves):
                if color != last:
                    following[compose(move, g), color if first is None else first, color] += count
        states = following
    result = Counter()
    for (g, first, last), count in states.items():
        if first != last:
            result[g] += count
    return result


def verify(d, m, k, witness):
    zero = (0,) * d
    unit = (1,) + zero[1:]
    identity = zero, 0
    p, q = ((unit, 0), (zero, 1)) if d == 2 else ((zero, 1), (unit, -1))
    generators = (identity, p, q)
    points = list(product(range(m), repeat=d))

    # The maps commute with shifts in h. Testing h=0 covers every h.
    for n in (4, 8, 16):
        if n >= len(witness):
            break
        counts = word_counts(generators, n)
        if sum(counts.values()) != 2**n + 2:
            raise AssertionError("incomplete cyclic word enumeration")
        for g in counts:
            if g[1] % k == 0 and any(apply(g, (y, 0), m, k) == (y, 0) for y in points):
                raise AssertionError(f"closed {n}-step word in the index-{d} example")
        print(f"index {d}, length {n}: all {sum(counts.values())} cyclic words excluded")

    for start in points:
        current = start, 0
        seen = set()
        for i, c in enumerate(witness):
            seen.add((i % 2, current))
            move = generators[int(c)]
            current = apply(inverse(move) if i % 2 else move, current, m, k)
        if current == (start, 0) and len(seen) == len(witness):
            print(f"index {d}: verified simple C{len(witness)} on a graph of {2*m**d*k} vertices")
            return
    raise AssertionError("the proposed cycle does not embed")


if __name__ == "__main__":
    verify(2, 3, 5, "0120121010210201")
    verify(3, 5, 14, "01010101021010101010101201012021")
