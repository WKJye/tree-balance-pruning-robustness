"""Certified score enclosures and ranking counts for any number of unseen clones."""

from fractions import Fraction as F
from itertools import combinations
from argparse import ArgumentParser

from compare_retained_rankings import SHARES
from compare_topology_rankings import shape_models
from single_clone_bounds import bound_extrema
from single_clone_model import SingleCloneModel
from single_clone import read_observation
from verify_balance import Tree
from verify_multiclone_stars import additional_reversals
from verify_multiclone_witness import short_graft, two_long_leaves


def balance(share):
    return 4 * share * (1 - share)


def local_limits(a, b, e):
    """a,b are surviving true masses in the two children, not normalized masses."""
    low, high = a / (a+b+e), (a+e) / (a+b+e)
    return min(balance(low), balance(high)), balance(max(low, min(F(1, 2), high)))


def outer_interval(model, e):
    """Bound B and 1-B from below using triples drawn entirely from survivors."""
    s = 1 - e
    w_max = (1 - s**3 * sum(q**3 for q in model.q.values())) / 3
    numerator_floor = deficit_floor = F(0)
    for pair in model.pairs:
        low = high = F(0)
        if pair.sides:
            a, b = (s * model.total[child] for child in pair.sides)
            low, high = local_limits(a, b, e)
        weight = s**3 * pair.mass * pair.kernel
        numerator_floor += weight * low
        deficit_floor += weight * (1 - high)
    return numerator_floor / w_max, 1 - deficit_floor / w_max


def corner_values(poly, corners):
    a, b, c, d = poly
    return tuple(a+b*t+(c+d*t)*u for t, u in corners)


def refined_interval(model, e, divisions=1):
    """Retain all-old triples and exactly-one-hidden triples, bounding the joint terms.

    Draw a hidden point H with probability proportional to its actual mass.
    For an old fork let a,b be its two surviving true masses and put m=a+b.
    Let d<=e be the hidden mass entering these two clades and v its fraction
    entering the first. For d=0 the following difference is zero for any v.
    The first share in the full tree is a/m + d(v-a/m)/(m+d). The mean first
    share obtained by placing the whole e at H is a/m + d(v-a/m)/(m+e).
    Their difference contains the factor d(e-d) <= e²/4. The exact identity
    balance(mean share) - mean(balance(share)) = 4*variance then gives the
    errors below. Crucially, this presents the all-old term as an expectation
    over the SAME H that generates the contribution of exactly-one-hidden
    triples. Minimize their combined lower bound over H on the original tree.

    Both the numerator N and the complementary deficit W-N are sums of
    nonnegative terms. Dropping all terms with two or more hidden draws gives
    lower bounds for both. W <= w_max whatever the partition of hidden mass.
    """
    s = 1-e
    w_max = (1-s**3 * sum(q**3 for q in model.q.values())) / 3
    old_pair_bounds = {}
    error_lower = error_deficit = F(0)
    for pair in model.pairs:
        bound = (F(0), F(0))
        if pair.sides:
            a, b = (s * model.total[child] for child in pair.sides)
            m = a+b
            bound = local_limits(a, b, e)
            # The true share differs from the mean singleton share by at most
            # max(a,b)/m * e²/[4m(m+e)]. Bound the change in 4z(1-z) using
            # its largest absolute slope on the feasible share interval.
            l, h = a/(m+e), (a+e)/(m+e)
            drift = max(abs(1-2*l), abs(1-2*h)) * max(a,b)/m * e**2/(m*(m+e))
            # Concavity gives 4*Var(singleton share) between 0 and (h-l)^2.
            weight = s**3 * pair.mass * pair.kernel
            error_lower += weight*drift
            error_deficit += weight*(drift+(h-l)**2)
        old_pair_bounds[pair.x, pair.y] = bound

    # Given the location of a single hidden draw, minimize the contribution
    # to N and to W-N separately. Geometric ratios have positive denominators.
    candidates = []
    for cell in model.cells:
        splits, triangles = model._cell_data(cell)
        new_pair_bounds = {x: local_limits(s*ab[0], s*ab[1], e) if ab else (F(0), F(0))
                           for x, ab in splits.items()}
        old_n = old_deficit = F(0)
        for row in triangles:
            value = row.pair.balance
            if row.receiving:
                a, b = row.receiving
                value = balance((s*a+e)/(s*(a+b)+e))
            weight = s**3 * row.pair.mass * row.pair.kernel
            old_n += weight * value
            old_deficit += weight * (1-value)
        repeated_n = sum(model.q[x]**2 * interval[0] for x, interval in new_pair_bounds.items())
        repeated_deficit = sum(model.q[x]**2 * (1-interval[1]) for x, interval in new_pair_bounds.items())

        grid = [F(i, divisions) for i in range(divisions+1)]
        t_intervals = list(zip(grid, grid[1:])) if cell[0] == "edge" else [(0, 0)]
        for t_interval in t_intervals:
            for u_interval in zip(grid, grid[1:]):
                corners = [(t,u) for t in t_interval for u in u_interval]
                cross_n, cross_deficit = repeated_n, repeated_deficit
                for row in triangles:
                    pair = row.pair
                    bounds = (old_pair_bounds[pair.x, pair.y], new_pair_bounds[pair.x], new_pair_bounds[pair.y])
                    polynomials = (row.old_numerator, row.x_numerator, row.y_numerator)
                    # A ratio of bilinear polynomials with positive denominator
                    # stays between its four corner values on each rectangle.
                    lows, deficits = [], []
                    columns = [corner_values(p, corners) for p in polynomials]
                    for denominator, *numerators in zip(corner_values(row.denominator, corners), *columns):
                        lows.append(sum(v*l for v,(l,h) in zip(numerators,bounds))/denominator)
                        deficits.append(sum(v*(1-h) for v,(l,h) in zip(numerators,bounds))/denominator)
                    cross_n += pair.mass * min(lows)
                    cross_deficit += pair.mass * min(deficits)
                candidates.append((old_n + e*s*s*cross_n, old_deficit + e*s*s*cross_deficit))
    n = min(v[0] for v in candidates) - error_lower
    d = min(v[1] for v in candidates) - error_deficit
    simple_lo, simple_hi = outer_interval(model, e)
    return max(simple_lo, n / w_max), min(simple_hi, 1 - d / w_max)


def pair_counts(models, e, n):
    ordered = {(i, j) if left.base > right.base else (j, i)
               for (i, left), (j, right) in combinations(enumerate(models), 2)
               if left.base != right.base}
    intervals = [refined_interval(tree, e, divisions=2) for tree in models]
    safe = {(h, l) for h, l in ordered if intervals[h][0] > intervals[l][1]}
    single = [bound_extrema(model, epsilon=e, max_splits=16) for model in models]
    flipped = {(h, l) for h, l in ordered
               if models[h].base + single[h].min_witness.value <
                  models[l].base + single[l].max_witness.value}
    if e == F(1, 50):
        h, l, leaf, scale = {2: (4, 5, "B", 10), 4: (3, 1, "0", 50),
                             5: (11, 5, "0", 50)}[n]
        high = two_long_leaves(models[h], e, scale)
        low = short_graft(models[l], e, leaf, F(1, scale), F(1, scale))
        witnesses = {(h, l): (high, low), **additional_reversals(models, n)}
        assert all(high < low for high, low in witnesses.values())
        assert not flipped.intersection(witnesses)
        flipped.update(witnesses)
    assert safe.isdisjoint(flipped) and flipped <= ordered
    return len(ordered), len(safe), len(flipped), len(ordered - safe - flipped)


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("tree", nargs="?", help="optional observation JSON; otherwise run the benchmarks")
    parser.add_argument("--epsilon", type=F, help="fixed total missing abundance")
    args = parser.parse_args()
    if args.tree:
        if args.epsilon is None or not 0 <= args.epsilon < 1:
            parser.error("a tree requires --epsilon with 0 <= epsilon < 1")
        model, _ = read_observation(args.tree)
        lo, hi = refined_interval(model, args.epsilon, divisions=2)
        print(f"Observed B*: {model.base}")
        print(f"Certified outer interval for true B*: [{lo}, {hi}]")
        print(f"Certified outer interval for true minus observed: [{lo-model.base}, {hi-model.base}]")
        raise SystemExit(0)
    if args.epsilon is not None:
        parser.error("--epsilon requires a tree")
    tree = Tree({"root": None, "A": "root", "B": "root"}, {"A": 1, "B": 1})
    two_leaf = [SingleCloneModel(tree, {"A": a, "B": 1-a}) for a in SHARES]
    print("family loss ordered certified_stable certified_reversible unresolved")
    for n, models in [(2, two_leaf), (4, shape_models(4)), (5, shape_models(5))]:
        losses = [F(1, 1000), F(1, 200), F(1, 100), F(1, 50)]
        if n == 2:
            losses.insert(1, F(1, 500))
        for e in losses:
            print(n, e, *pair_counts(models, e, n))
