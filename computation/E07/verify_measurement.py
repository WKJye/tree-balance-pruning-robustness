"""Independent checks for clade merging and the finite-depth bulk intervals."""

from fractions import Fraction
from math import comb, isclose, log
from random import Random

from bulk_bounds import EXAMPLE, IncompatibleData, entropy_mass, score_bounds


def contributions(parents, own):
    children = [[] for _ in parents]
    for i in range(1, len(own)):
        children[parents[i]].append(i)
    mass = list(own)
    a = [0.0] * len(own)
    b = [0.0] * len(own)
    for i in reversed(range(len(own))):
        splits = [mass[c] for c in children[i] if mass[c] > 0]
        b[i] = sum(splits)
        mass[i] += b[i]
        if len(splits) >= 2:
            a[i] = sum(x * log(b[i] / x) for x in splits) / log(len(splits))
    return mass, a, b, children


def verify_merges():
    rng = Random(11107)
    used = 0
    degrees = set()
    for _ in range(200):
        n = rng.randint(5, 15)
        parents = [None] + [rng.randrange(i) for i in range(1, n)]
        own = [rng.randrange(1, 16) for _ in parents]
        mass, a, b, kids = contributions(parents, own)
        score = sum(a) / sum(b)
        for w in range(1, n):
            v = parents[w]
            group = [w]
            for g in group:
                group.extend(kids[g])
            new_own = own.copy()
            for g in group:
                new_own[g] = 0
            new_own[v] += mass[w]
            _, new_a, new_b, _ = contributions(parents, new_own)
            if sum(new_b) == 0:
                continue
            k = len(kids[v])
            degrees.add(min(k, 3))
            t, m = mass[w], b[v]
            loss = gain = 0.0
            if k >= 2:
                loss = (t * log(m / t) + (m - t) * log(m / (m - t))) / log(k)
            if k >= 3:
                sibling_entropy_mass = sum(mass[c] * log((m - t) / mass[c]) for c in kids[v] if c != w)
                gain = sibling_entropy_mass * (1 / log(k - 1) - 1 / log(k))
            removed_depth = t + sum(b[g] for g in group)
            change = (score * removed_depth - sum(a[g] for g in group) - loss + gain) / (sum(b) - removed_depth)
            assert isclose(sum(new_a) / sum(new_b) - score, change, abs_tol=2e-12)
            used += 1
    assert degrees == {1, 2, 3}
    return used


def verify_binary_coverage():
    depth = 32
    intervals = []
    for count in range(depth + 1):
        try:
            intervals.append(score_bounds(**{**EXAMPLE, "markers": [[1, count, depth]]}))
        except IncompatibleData:
            intervals.append(None)
    coverage = []
    for numerator in range(1, 20):
        p = Fraction(numerator, 20)
        vaf = p / 2
        true_lo, true_hi = entropy_mass((p, 1 - p))
        # At the balanced point the target is known exactly. Else certify a
        # success only when the whole logarithm enclosure is covered.
        if p == Fraction(1, 2):
            true_lo = true_hi = Fraction(1)
        successes = [i for i, iv in enumerate(intervals)
                     if iv is not None and iv[0] <= true_lo <= true_hi <= iv[1]]
        covered = sum(comb(depth, i) * vaf ** i * (1 - vaf) ** (depth - i) for i in successes)
        assert covered >= Fraction(19, 20)
        coverage.append(covered)
    return min(coverage)


def verify_general_trees():
    rng = Random(7822)
    for i in range(100):
        n = rng.randint(4, 13)
        parents = [None] + [rng.randrange(k) for k in range(1, n)]
        internal = set(parents[1:])
        zero = [k for k in internal if rng.randrange(2)]
        own = [0 if k in zero else rng.randint(1, 15) for k in range(n)]
        mass, a, b, _ = contributions(parents, own)
        depth = 10000
        purity, error = Fraction(4, 5), Fraction(1, 100)
        slope = purity * (1 - 2 * error) / 2
        markers = []
        for v in range(1, n):
            if i % 3 == 0 and rng.randrange(2):
                continue
            count = round(depth * (error + slope * Fraction(mass[v], sum(own))))
            markers.append([v, count, depth])
        low, high = score_bounds(parents, zero, markers, purity, error)
        reference = sum(a) / sum(b)
        assert 0 <= low <= high <= 1
        assert float(low) - 1e-12 <= reference <= float(high) + 1e-12
    assert score_bounds([None, 0, 0], [0], []) == (0, 1)
    for args in (([None], [], []), ([None, 0, 0], [0], [[1, 1000, 1000]])):
        try:
            score_bounds(*args)
        except IncompatibleData:
            continue
        raise AssertionError("expected undefined score or incompatible data")


if __name__ == "__main__":
    print("Single-clade merges checked:", verify_merges())
    print("D=32, 19 positive weight pairs, smallest certified coverage:", float(verify_binary_coverage()))
    verify_general_trees()
    print("100 general read-count trees and boundary cases passed.")
