"""Exact checks for topology contrasts, sampling, and pruning stability."""

from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial, prod
from random import Random

from verify_balance import Tree, normalize, pair_sums, ratio


def ultrametric(shape, leaf_depth=3):
    """Nested tuples are branch points. Strings are leaves at the stated depth."""
    parent, height = {(): None}, {(): 0}

    def visit(node, daughters):
        for i, daughter in enumerate(daughters):
            if isinstance(daughter, str):
                parent[daughter] = node
                height[daughter] = leaf_depth
            else:
                child = node + (i,)
                parent[child] = node
                height[child] = height[node] + 1
                visit(child, daughter)

    visit((), shape)
    return Tree(parent, {x: height[x] - height[a] for x, a in parent.items() if a is not None})


def branch_profile(tree, vertices):
    """Child-group counts at the LCA for distinct, pairwise incomparable vertices."""
    if any((x, y) not in tree.sides for x, y in combinations(vertices, 2)):
        return ()
    paths = [tree.path[x] for x in vertices]
    for level in zip(*paths):
        counts = Counter(level)
        if len(counts) > 1:
            return tuple(sorted(counts.values()))
    return ()


def pattern_probability(tree, p, profile):
    size = sum(profile)
    terms = (prod(p[x] for x in nodes) for nodes in combinations(p, size)
             if branch_profile(tree, nodes) == profile)
    return factorial(size) * sum(terms, F(0))


def check_topology():
    star = ultrametric(("A", "B", "C", "D"))
    symmetric = ultrametric((("A", "B"), ("C", "D")))
    comb_tree = ultrametric(("A", ("B", ("C", "D"))))
    four = normalize(dict.fromkeys("ABCD", 1))
    for tree, raw, averaged, triple in (
        (star, 1, 1, F(3, 8)), (symmetric, 1, 1, 0),
        (comb_tree, F(407, 504), F(6967, 8400), 0),
    ):
        assert ratio(pair_sums(tree, four, "path")) == raw
        assert ratio(pair_sums(tree, four, "averaged")) == averaged
        assert pattern_probability(tree, four, (1, 1, 1)) == triple
    six = normalize(dict(A=2, B=2, C=1, D=1, E=1, F=1))
    two_four = ultrametric((("A", "B"), (("C", "D"), ("E", "F"))))
    three_three = ultrametric((("A", ("C", "D")), ("B", ("E", "F"))))
    for tree, expected in ((two_four, F(15, 1024)), (three_three, 0)):
        for metric in ("path", "averaged"):
            assert ratio(pair_sums(tree, six, metric)) == 1
        assert pattern_probability(tree, six, (1, 1, 1)) == 0
        assert pattern_probability(tree, six, (1, 4)) == expected
    print("Four-leaf comb: B=407/504, B*=6967/8400; six-leaf 1+4: 15/1024 versus 0.")
    ternary = ultrametric(tuple("ABC"), leaf_depth=1)
    for t in (F(0), F(1, 10**6), F(1, 10), F(1, 3), F(1, 2), F(1)):
        p = {"A": (1 - t) / 2, "B": (1 - t) / 2, "C": t}
        deficit = 2 * t * (5 + t) * (1 - 3*t)**2 / (3 * (1 + t)**4)
        assert 1 - ratio(pair_sums(ternary, p, "averaged")) == deficit


def check_sampling():
    # Each draw independently yields either a retained leaf or one missing observation.
    tree = ultrametric(tuple("ABCD"))
    p = normalize(dict(A=4, B=3, C=2, D=1))
    detection = F(2, 3)
    outcomes = {x: detection * v for x, v in p.items()}
    outcomes[None] = 1 - detection
    targets = {k: F(0) for k in (3, 4)}
    probabilities = targets.copy()
    for result in product(outcomes, repeat=4):
        kept = [x for x in result if x is not None]
        k = len(kept)
        if k < 3:
            continue
        event_count = sum(branch_profile(tree, nodes) == (1, 1, 1)
                          for nodes in combinations(kept, 3))
        probability = prod(outcomes[x] for x in result)
        targets[k] += probability * F(event_count, comb(k, 3))
        probabilities[k] += probability
    expected = pattern_probability(tree, p, (1, 1, 1))
    for k in (3, 4):
        assert probabilities[k] == comb(4, k) * detection**k * (1 - detection)**(4-k)
        assert targets[k] / probabilities[k] == expected
    print(f"MCAR triplet U-statistic: exact conditional expectation {expected} at K=3 and K=4.")


def check_bounds():
    rng = Random(703)
    eps_max = 0
    informative = 0
    for trial in range(180):
        size = rng.randint(4, 10)
        parent = {0: None, 1: 0, 2: 0, 3: 0}
        parent.update({x: rng.randrange(x) for x in range(4, size)})
        tree = Tree(parent, {x: F(rng.randint(1, 30), rng.randint(1, 9)) for x in range(1, size)})
        base = {x: rng.randint(1, 5) for x in range(size)}
        # Include near-point masses on leaves and interior vertices.
        if trial % 2:
            base[rng.randrange(size)] += 500
        p = normalize(base)
        retained = set(rng.sample(list(parent), rng.randrange(1, size)))
        q = normalize({x: base[x] for x in retained})
        eps = 1 - sum(p[x] for x in retained)
        before = pattern_probability(tree, p, (1, 1, 1))
        after = pattern_probability(tree.reduced(q, suppress=True, retain_root=True), q, (1, 1, 1))
        assert abs(after - before) <= 1 - (1 - eps)**3
        eps_max = max(eps, eps_max)
        # Tiny transfers make 48 * L1 < 1, so the bounds exercise more than the range [0,1].
        rate = F(1, rng.randint(120, 2000))
        mixed = {x: (1 - rate) * p[x] + rate * q.get(x, 0) for x in p}
        delta = sum(abs(mixed[x] - p[x]) for x in p)
        change = abs(ratio(pair_sums(tree, p, "averaged")) - ratio(pair_sums(tree, mixed, "averaged")))
        assert change <= 48 * delta < 1
        informative += int(change > 0)
    assert informative and eps_max > F(1, 2)
    print(f"180 exact pruning and B* stability checks, including {informative} nonzero B* changes.")


if __name__ == "__main__":
    check_topology()
    check_sampling()
    check_bounds()
