"""Exact 2% rank reversals from finite groups of long hidden root children."""

from fractions import Fraction as F
from math import comb

from compare_retained_rankings import SHARES
from compare_topology_rankings import shape_models
from verify_multiclone_witness import graft_score, short_graft, two_leaves
from verify_single_clone_examples import balance


def grouped_star_score(model, e, length, sizes):
    """Each group receives e/len(sizes) in equal leaves, all with the specified length."""
    s = 1-e
    tree = model.tree
    q = model.q
    distance = {x: length + tree.height[x] for x in q}
    atoms = [e/(count*len(sizes)) for count in sizes]
    total_cubes = s**3 * sum(w**3 for w in q.values()) + sum(n*h**3 for n, h in zip(sizes, atoms))
    denominator = (1-total_cubes)/3
    numerator = F(0)

    for pair in model.pairs:
        x, y = pair.x, pair.y
        d = tree.distance[x, y]
        kernel = s*pair.kernel + e*2*d/(distance[x] + distance[y] + d)
        numerator += s**2 * pair.mass * pair.balance * kernel

    for x, w in q.items():
        if x == tree.root:
            continue
        side_mass = s * model.total[tree.path[x][1]]
        survivor_kernel = sum(2*distance[x]*v/(distance[x]+distance[y]+tree.distance[x, y])
                              for y, v in q.items())
        for count, h in zip(sizes, atoms):
            # A different hidden anchor has distance 2L to the hidden endpoint.
            kernel = s*survivor_kernel + h + (e-h)*distance[x]/(length+distance[x])
            numerator += s*w * count*h * kernel * balance(side_mass, h)

    old_anchor = sum(s*w*2*length/(length+distance[x]) for x, w in q.items())
    for i, (count, h) in enumerate(zip(sizes, atoms)):
        for j in range(i+1):
            k = atoms[j]
            pairs = comb(count, 2) if i == j else count*sizes[j]
            # A third, distinct hidden leaf gives the equilateral ratio 2/3.
            kernel = old_anchor + h+k + (e-h-k)*F(2, 3)
            numerator += pairs*h*k * kernel * balance(h, k)
    return numerator/denominator


def direct_star(model, e, length, sizes):
    parents, lengths = model.tree.parent.copy(), model.tree.length.copy()
    hidden = {}
    for group, count in enumerate(sizes):
        for i in range(count):
            leaf = f"hidden-{group}-{i}"
            parents[leaf] = model.tree.root
            lengths[leaf] = length
            hidden[leaf] = e/(len(sizes)*count)
    return graft_score(model, e, parents, lengths, hidden)


CASES = {
    2: [(1, 3, (5,), 50, "B"), (5, 6, (64, 2048), 10000, "B")],
    5: [(3, 0, (10,), 500, "0"), (7, 1, (2,), 10000, "0")],
}


def additional_reversals(models, n):
    """Return verified index pairs at e=1/50, supplementing the two-hidden witnesses."""
    e = F(1, 50)
    result = {}
    for h, l, groups, length, leaf in CASES.get(n, []):
        high = grouped_star_score(models[h], e, length, groups)
        low = short_graft(models[l], e, leaf, F(1, 4096), F(1, 4095))
        assert models[h].base > models[l].base and high < low
        if sum(groups) <= 12:
            assert high == direct_star(models[h], e, length, groups)
        result[h, l] = (high, low)
    return result


if __name__ == "__main__":
    models = [two_leaves(a) for a in SHARES]
    # Check unequal weights and a within-group pair against a literal five-hidden tree.
    assert grouped_star_score(models[0], F(1, 50), 10, (2, 3)) == direct_star(models[0], F(1, 50), 10, (2, 3))
    for n, cohort in ((2, models), (5, shape_models(5))):
        for pair, (high, low) in additional_reversals(cohort, n).items():
            print(f"{n} leaves, pair {pair}, e=1/50: {high} < {low}")
