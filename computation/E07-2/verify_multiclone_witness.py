"""Finite, rational many-clone counterexamples for both error directions and ranking."""

from fractions import Fraction as F

from compare_topology_rankings import shape_models
from single_clone_bounds import bound_extrema
from single_clone_model import SingleCloneModel
from verify_balance import Tree, pair_sums, ratio
from verify_single_clone_examples import endpoints


def two_leaves(heavy):
    tree = Tree({"r": None, "A": "r", "B": "r"}, {"A": 1, "B": 1})
    return SingleCloneModel(tree, {"A": heavy, "B": 1-heavy})


def graft_score(model, epsilon, parent, length, hidden):
    augmented = Tree(parent, length)
    mass = {x: (1-epsilon)*q for x, q in model.q.items()}
    assert not mass.keys() & hidden.keys() and sum(hidden.values()) == epsilon
    for x in model.tree.parent:
        for y in model.tree.parent:
            assert augmented.distance[x, y] == model.tree.distance[x, y]
            assert (x in model.tree.path[y]) == (x in augmented.path[y])
    mass.update(hidden)
    return ratio(pair_sums(augmented, mass, "averaged"))


def two_long_leaves(model, epsilon, long):
    parent, length = model.tree.parent.copy(), model.tree.length.copy()
    for leaf in ("X", "Y"):
        parent[leaf], length[leaf] = model.tree.root, long
    return graft_score(model, epsilon, parent, length, {"X": epsilon/2, "Y": epsilon/2})


def short_graft(model, epsilon, leaf, last_fraction, pendant, *, cherry=False):
    parent, length = model.tree.parent.copy(), model.tree.length.copy()
    old_length = length[leaf]
    attach = "inserted"
    parent[attach], parent[leaf] = parent[leaf], attach
    length[attach], length[leaf] = old_length*(1-last_fraction), old_length*last_fraction
    if cherry:
        parent["fork"], length["fork"] = attach, pendant
        for x in ("X", "Y"):
            parent[x], length[x] = "fork", pendant
        hidden = {"X": epsilon/2, "Y": epsilon/2}
    else:
        parent["X"], length["X"] = attach, pendant
        hidden = {"X": epsilon}
    return graft_score(model, epsilon, parent, length, hidden)


def check_both_ends():
    e, a = F(1, 100), F(1, 2)
    model = two_leaves(a)
    scores = endpoints(a, e).values()
    lower, upper = min(scores), max(scores)
    assert (lower, upper) == (F(100296801, 104060401), F(102078999, 103030100))
    below = two_long_leaves(model, e, 50)
    above = short_graft(model, e, "B", F(1, 1000), F(1, 1000), cherry=True)
    assert below == F(6383309240101, 6629993500000) < lower
    assert above == F(9288355449616141, 9374810809000000) > upper
    print(f"balanced two-leaf tree, e={e}: {below} < {lower} <= {upper} < {above}")


def check_equal_star():
    e = a = F(1, 2)
    single = max(endpoints(a, e).values())
    full = two_long_leaves(two_leaves(a), e, 1)
    assert single == F(74, 81) < full == 1


def check_rank(label, high, low, e, leaf, scale):
    if len(high.q) == 2:
        first = endpoints(max(high.q.values()), e).values()
        second = endpoints(max(low.q.values()), e).values()
        guaranteed = min(first) - max(second)
    else:
        opts = dict(epsilon=e, tolerance=F(1, 10**7), max_splits=128)
        first, second = bound_extrema(high, **opts), bound_extrema(low, **opts)
        guaranteed = high.base + first.minimum.lo - low.base - second.maximum.hi
    assert guaranteed > 0
    after_high = two_long_leaves(high, e, scale)
    after_low = short_graft(low, e, leaf, F(1, scale), F(1, scale))
    assert after_high < after_low
    print(f"{label}, e={e}: single-clone gap >= {float(guaranteed):.10f}; "
          f"multi-clone {after_high} < {after_low}")


if __name__ == "__main__":
    check_both_ends()
    check_equal_star()
    check_rank("two-leaf benchmark", two_leaves(F(7, 10)), two_leaves(F(3, 4)),
               F(1, 50), "B", 10)
    four, five = shape_models(4), shape_models(5)
    check_rank("four-leaf benchmark", four[3], four[1], F(1, 50), "0", 50)
    check_rank("five-leaf benchmark", five[11], five[5], F(1, 50), "0", 50)
    check_rank("original A/B", two_leaves(F(2, 3)), two_leaves(F(3, 4)),
               F(1, 32), "B", 100)
