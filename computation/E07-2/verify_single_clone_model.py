"""Compare the one-clone model with literal grafts and exact known extrema."""

from fractions import Fraction as F
from random import Random

from single_clone_bounds import Interval, bound_extrema
from single_clone_model import SingleCloneModel
from verify_balance import Tree, normalize, pair_sums, random_mass, ratio


def graft(tree, cell, t, u):
    """Construct an actual positive-length pendant edge without using model internals."""
    kind, v = cell
    parent, length = dict(tree.parent), dict(tree.length)
    new, joint = object(), object()
    if kind == "edge":
        parent[joint], parent[v] = parent[v], joint
        length[joint], length[v] = t * length[v], (1 - t) * length[v]
        v = joint
    parent[new], length[new] = v, u / (1 - u)
    return Tree(parent, length), new


def contains(enclosure, point):
    if isinstance(enclosure, Interval):
        return enclosure.lo <= point <= enclosure.hi
    return enclosure == point


def check_tree(tree, q, rng):
    model = SingleCloneModel(tree, q)
    assert model.base == ratio(pair_sums(tree, q, "averaged"))
    small = F(1, 10**10)
    count = 0
    for cell in model.cells:
        t = F(rng.randrange(1, 6), 6)
        for u in (F(1, 10**8), F(rng.randrange(1, 9), 9), 1 - F(1, 10**8)):
            extended, leaf = graft(tree, cell, t, u)
            slope = model.value(cell, t, u)
            assert model.value(cell, t, u, F(0)) == 0
            for epsilon in (small, F(1, 7), F(4, 5)):
                p = {x: (1 - epsilon) * w for x, w in q.items()}
                p[leaf] = epsilon
                expected = ratio(pair_sums(extended, p, "averaged")) - model.base
                assert model.value(cell, t, u, epsilon) == expected
                if epsilon == small:
                    assert abs(expected / epsilon - slope) < F(1, 10**6)
                count += 1
        tbox, ubox = Interval(F(1, 7), F(6, 7)), Interval(F(1, 10), F(9, 10))
        ebox = Interval(F(1, 12), F(1, 8))
        for e, sample in ((None, None), (ebox, F(1, 10))):
            enclosure = model.value(cell, tbox, ubox, e)
            for t, u in ((tbox.lo, ubox.lo), (tbox.hi, ubox.hi), (F(1, 2), F(1, 2))):
                assert contains(enclosure, model.value(cell, t, u, sample))
    return count


def check_random(seed=143, trials=35):
    rng = Random(seed)
    total = 0
    for _ in range(trials):
        nodes = list(range(rng.randrange(2, 9)))
        parent = {0: None, **{x: rng.randrange(x) for x in nodes[1:]}}
        lengths = {x: F(rng.randint(1, 7), rng.randint(1, 3)) for x in nodes[1:]}
        tree = Tree(parent, lengths)
        total += check_tree(tree, random_mass(rng, nodes), rng)
    # Force positive internal mass, unoccupied arms, an occupied chain and singleton.
    tree = Tree({"r": None, "v": "r", "empty": "r", "x": "v", "y": "v"},
                {"v": 1, "empty": 3, "x": 2, "y": 1})
    for weights in ({"v": 3, "x": 2, "y": 4}, {"r": 3, "x": 2}, {"v": 1}):
        total += check_tree(tree, normalize(weights), rng)
    return total


def check_extrema():
    tree = Tree({"r": None, "A": "r", "B": "r"}, {"A": 1, "B": 1})
    model = SingleCloneModel(tree, normalize({"A": 2, "B": 1}))
    known = (
        (None, F(-4), F(4, 9)),
        ((F(0), F(1, 100)), F(1260818878, 1477648619) - model.base,
         F(6457, 7225) - model.base),
    )
    for epsilon, minimum, maximum in known:
        result = bound_extrema(model, epsilon=epsilon, tolerance=F(1, 200), max_splits=250)
        assert result.converged
        assert contains(result.minimum, minimum) and contains(result.maximum, maximum)

    # For this fixed attachment, the optimum can occur at an interior pendant length.
    tree = Tree({"o": None, "A": "o", "v": "o", "B": "v", "C": "v"},
                {"A": 16, "v": 8, "B": 1, "C": 2})
    model = SingleCloneModel(tree, normalize({"A": 1, "B": 7, "C": 4}))
    slopes = [model.value(("edge", "C"), F(1, 2), u) for u in (F(0), F(99, 100), F(1))]
    assert slopes == [F(45263821, 308339460), F(-6285315433, 25200821250),
                      F(-1465841, 5929605)]
    assert slopes[1] < min(slopes[0], slopes[2])


if __name__ == "__main__":
    count = check_random()
    check_extrema()
    print(f"Passed {count} direct rational grafts, interval checks and exact extremum checks (seed 143).")
