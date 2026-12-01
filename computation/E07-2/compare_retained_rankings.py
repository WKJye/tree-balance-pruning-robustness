"""Exact equal-loss ranking benchmark on ten observed two-leaf trees.

Run with python3 -B E07-2/compare_retained_rankings.py. All comparisons,
finite graft witnesses, and mass-cap certificates use rational arithmetic.
"""

from fractions import Fraction as F
from itertools import combinations

from verify_balance import Tree, pair_sums, ratio
from verify_single_clone_examples import (
    bernstein_nonnegative,
    common_denominator,
    endpoints,
    power_coefficients,
)


SHARES = tuple(F(k, 20) for k in range(10, 20))
LOSSES = tuple(map(F, ("0.001", "0.002", "0.005", "0.01", "0.02")))


def observed(a):
    return 4 * a * (1 - a)


def old_interval(a, e, use_denominator):
    radius = min(1, 96 * e)
    if use_denominator:
        radius = min(radius, 25 * e / (2 * a * (1 - a)))
    return max(0, observed(a) - radius), min(1, observed(a) + radius)


def certified_cap_interval(a, cap, fixed):
    """Prove that the proposed endpoints enclose every loss in [0, cap]."""
    low, high = min(observed(a), fixed[0]), max(observed(a), fixed[1])
    # The common positive denominator D gives endpoint scores N/D of degree
    # at most 11 after clearing D. Prove N-low*D and high*D-N nonnegative
    # throughout the interval via Bernstein coefficients. The candidates
    # themselves are in the closure at mass zero or cap.
    masses = [cap * i / 11 for i in range(12)]
    rows = [endpoints(a, e) for e in masses]
    denominators = [common_denominator(a, e) for e in masses]
    for key in rows[0]:
        for bound, sign in ((low, 1), (high, -1)):
            values = [sign * (row[key] - bound) * d for row, d in zip(rows, denominators)]
            if not bernstein_nonnegative(power_coefficients(values)):
                raise ArithmeticError(f"Inconclusive cap certificate for {a}, {cap}, {key}")
    return low, high


def finite_graft(a, e, key, offset):
    """Move a kernel endpoint 0 or 1 inward and build an actual positive-length tree."""
    branch, end, *fork = key
    t = offset if end == 0 else 1 - offset
    parent = {"r": None, "A": "r", "B": "r"}
    length = {"A": 1, "B": 1}
    if branch == "root":
        parent["Z"] = "r"
        length["Z"] = 2 * (1 - t) / t
    elif fork[0]:
        parent.update({"v": "r", branch: "v", "Z": "v"})
        length.update({"v": 1 - t, branch: t, "Z": t / (1 - t)})
    else:
        parent["Z"] = branch
        length["Z"] = 2 * t / (1 - t)
    mass = {"A": (1-e)*a, "B": (1-e)*(1-a), "Z": e}
    return ratio(pair_sums(Tree(parent, length), mass, "averaged"))


def benchmark(e):
    keys = {a: endpoints(a, e) for a in SHARES}
    fixed = {a: (min(row.values()), max(row.values())) for a, row in keys.items()}
    capped = {a: certified_cap_interval(a, e, fixed[a]) for a in SHARES}
    old_global = {a: old_interval(a, e, False) for a in SHARES}
    old_combined = {a: old_interval(a, e, True) for a in SHARES}
    pairs = set(combinations(SHARES, 2))

    def retained(intervals):
        # Pair order is (higher observed score, lower observed score). No bounds
        # touch at these particular losses, so there is no tie convention to apply.
        assert all(intervals[a][0] != intervals[b][1] for a, b in pairs)
        return {(a, b) for a, b in pairs if intervals[a][0] > intervals[b][1]}

    global_safe = retained(old_global)
    combined_safe = retained(old_combined)
    fixed_safe = retained(fixed)
    cap_safe = retained(capped)
    assert global_safe <= combined_safe <= fixed_safe
    # This empirical equality is independently checked, not assumed: it also
    # implies the same counts when there is one shared unknown e <= cap.
    assert fixed_safe == cap_safe
    reversals = sorted(pairs - fixed_safe)
    for a, b in reversals:
        ka, kb = min(keys[a], key=keys[a].get), max(keys[b], key=keys[b].get)
        # For this benchmark, moving each limit endpoint 1/100 inward suffices.
        assert finite_graft(a, e, ka, F(1, 100)) < finite_graft(b, e, kb, F(1, 100))
    return (len(global_safe), len(combined_safe), len(fixed_safe), len(cap_safe),
            len(fixed_safe-global_safe), len(fixed_safe-combined_safe), reversals)


if __name__ == "__main__":
    print("loss | global | combined | sharp fixed | sharp cap | extra vs global | extra vs combined | reversible pairs")
    for loss in LOSSES:
        *counts, reversible_pairs = benchmark(loss)
        labels = ", ".join(f"({a}, {b})" for a, b in reversible_pairs) or "none"
        print(" | ".join(map(str, (loss, *counts, labels))))
