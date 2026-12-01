"""Finite-depth J^1 bounds for a fixed clone tree with diploid clade markers.

Pass a JSON file in the format shown by --example, or run without arguments
for a two-clone example. All reported interval endpoints round outwards.
"""

import argparse
import json
import sys
from fractions import Fraction
from functools import cache
from math import isqrt
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parents[1] / "E01"))
from arbitrary_weights import log_interval


class IncompatibleData(ValueError):
    """The simultaneous read intervals and tree constraints are disjoint."""


@cache
def log_integer(n):
    if n == 1:
        return Fraction(0), Fraction(0)
    return log_interval(n, 42)


def log_rational(x):
    a, b = log_integer(x.numerator)
    c, d = log_integer(x.denominator)
    return a - d, b - c


def radius(log_upper, depth):
    """Round an upper Hoeffding radius up to a multiple of 2^-48."""
    square = log_upper * (1 << 96) / (2 * depth)
    root = isqrt(square.numerator // square.denominator)
    return Fraction(root + (root * root < square), 1 << 48)


def entropy_mass(values):
    """Enclose sum x_i log(sum x / x_i) / log(number of children)."""
    if len(values) < 2 or not any(values):
        return Fraction(0), Fraction(0)
    total = sum(values)
    lo = hi = Fraction(0)
    for x in values:
        if x:
            a, b = log_rational(total / x)
            lo += x * max(0, a)
            hi += x * b
    base_lo, base_hi = log_integer(len(values))
    return lo / base_hi, min(total, hi / base_lo)


def check_interval(lo, hi):
    if lo > hi:
        raise IncompatibleData("No abundance vector satisfies the read intervals and tree constraints.")


def score_bounds(parents, zero_own, markers, purity="1", error="0", alpha="1/20"):
    """parents[0] is null; each other parent precedes its child.

    zero_own lists nodes known to contain no cells of their own.
    Each marker is [clade root, alternative reads, total depth].
    Returns a conservative interval conditional on the fixed structural degrees.
    """
    purity, error, alpha = (Fraction(str(x)) for x in (purity, error, alpha))
    if not (0 < purity <= 1 and 0 <= error < Fraction(1, 2) and 0 < alpha < 1):
        raise ValueError("Require 0 < purity <= 1, 0 <= error < 1/2 and 0 < alpha < 1.")
    if not parents or parents[0] is not None:
        raise ValueError("Use null for the first (root) parent.")
    n = len(parents)
    children = [[] for _ in parents]
    for node, parent in enumerate(parents[1:], 1):
        if type(parent) is not int or not 0 <= parent < node:
            raise ValueError("Each non-root parent must be an earlier node index.")
        children[parent].append(node)
    zero_own = set(zero_own)
    if any(type(i) is not int or not 0 <= i < n for i in zero_own):
        raise ValueError("Unknown node in zero_own.")

    lo, hi = [Fraction(0)] * n, [Fraction(1)] * n
    lo[0] = Fraction(1)
    slope = purity * (1 - 2 * error) / 2
    if markers:
        log_upper = log_rational(2 * len(markers) / alpha)[1]
    for node, count, depth in markers:
        if any(type(i) is not int for i in (node, count, depth)) or not (0 <= node < n and depth > 0 and 0 <= count <= depth):
            raise ValueError("Require a valid clade, integer depth > 0 and 0 <= count <= depth.")
        center = Fraction(count, depth)
        margin = radius(log_upper, depth)
        lo[node] = max(lo[node], (center - margin - error) / slope)
        hi[node] = min(hi[node], (center + margin - error) / slope)

    for node in reversed(range(n)):
        kids = children[node]
        lo[node] = max(lo[node], sum(lo[c] for c in kids))
        if node in zero_own:
            hi[node] = min(hi[node], sum((hi[c] for c in kids), Fraction(0)))
        check_interval(lo[node], hi[node])
    for node, kids in enumerate(children):
        low_sum, high_sum = sum(lo[c] for c in kids), sum(hi[c] for c in kids)
        for c in kids:
            old_hi = hi[c]
            hi[c] = min(old_hi, hi[node] - (low_sum - lo[c]))
            if node in zero_own:
                lo[c] = max(lo[c], lo[node] - (high_sum - old_hi))
            check_interval(lo[c], hi[c])

    if sum(hi[1:]) == 0:
        raise IncompatibleData("All feasible mass is at the root; J^1 is undefined.")
    if n == 3 and children[0] == [1, 2] and 0 in zero_own:
        # The feasible parameter is x in [lo[1], hi[1]], with sibling 1-x.
        def binary(x):
            return entropy_mass((x, 1 - x))
        closest = max(lo[1], min(Fraction(1, 2), hi[1]))
        return min(binary(lo[1])[0], binary(hi[1])[0]), binary(closest)[1]

    num_lo = sum((entropy_mass([lo[c] for c in kids])[0] for kids in children), Fraction(0))
    num_hi = sum((entropy_mass([hi[c] for c in kids])[1] for kids in children), Fraction(0))
    den_lo, den_hi = sum(lo[1:]), sum(hi[1:])
    upper = min(Fraction(1), num_hi / den_lo) if den_lo else Fraction(1)
    return num_lo / den_hi, upper


EXAMPLE = dict(parents=[None, 0, 0], zero_own=[0], markers=[[1, 400, 1000]],
               purity="1", error="0", alpha="1/20")


def outward_text(x, upper, digits=8):
    scale = 10 ** digits
    rounded = -(-x * scale // 1) if upper else x * scale // 1
    return f"{rounded // scale}.{rounded % scale:0{digits}d}"


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("file", nargs="?", help="JSON tree and read counts")
    parser.add_argument("--example", action="store_true", help="print example input")
    args = parser.parse_args()
    if args.example:
        print(json.dumps(EXAMPLE, indent=2))
    else:
        data = json.loads(Path(args.file).read_text(), parse_float=str) if args.file else EXAMPLE
        try:
            lower, upper = score_bounds(**data)
        except ValueError as exc:
            parser.exit(2, f"{exc}\n")
        print(f"[{outward_text(lower, False)}, {outward_text(upper, True)}]")
