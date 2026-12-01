"""Exact arithmetic checks for the pruning and metric claims in E07-2."""

from fractions import Fraction as F
from itertools import combinations
from random import Random


class Tree:
    """A finite rooted tree with positive incoming lengths except at its root."""

    def __init__(self, parent, length):
        self.parent = parent
        self.length = length
        self.children = {x: [] for x in parent}
        self.path = {}
        self.height = {}
        for x, ancestor in parent.items():
            if ancestor is not None:
                self.children[ancestor].append(x)
                assert length[x] > 0
            chain = [x]
            while parent[chain[-1]] is not None:
                chain.append(parent[chain[-1]])
            self.path[x] = chain[::-1]
            self.height[x] = sum(length[v] for v in chain[:-1])
        self.root, = (x for x in parent if parent[x] is None)
        self.distance = {(x, x): 0 for x in parent}
        self.sides = {}
        for x, y in combinations(parent, 2):
            left, right = self.path[x], self.path[y]
            common = 0
            while common < min(len(left), len(right)) and left[common] == right[common]:
                common += 1
            lca = left[common - 1]
            self.distance[x, y] = self.distance[y, x] = (
                self.height[x] + self.height[y] - 2 * self.height[lca]
            )
            if common < min(len(left), len(right)):
                self.sides[x, y] = self.sides[y, x] = (left[common], right[common])

    def subtree_masses(self, p):
        total = dict.fromkeys(self.parent, F(0))
        for x, mass in p.items():
            if mass:
                for ancestor in self.path[x]:
                    total[ancestor] += mass
        return total

    def reduced(self, p, suppress, retain_root):
        """Keep the support and its connecting paths, optionally removing unary points."""
        occupied = {a for x in p if p[x] > 0 for a in self.path[x]}
        keep = {
            a for a in occupied
            if (not suppress or p.get(a, 0) or (a == self.root and retain_root)
                or sum(c in occupied for c in self.children[a]) >= 2)
        }
        parent, length = {}, {}
        for x in keep:
            ancestor = next((v for v in reversed(self.path[x][:-1]) if v in keep), None)
            parent[x] = ancestor
            if ancestor is not None:
                length[x] = self.height[x] - self.height[ancestor]
        return Tree(parent, length)


def normalize(weights):
    total = sum(weights.values())
    return {x: F(value, total) for x, value in weights.items() if value}


def evenness(a, b):
    return 4 * a * b / (a + b) ** 2


def anchored_distance(tree, x, y, anchor):
    distance = tree.distance
    perimeter = distance[x, y] + distance[x, anchor] + distance[y, anchor]
    return F(2 * distance[x, y], perimeter) if perimeter else F(0)


def pair_sums(tree, p, metric):
    """Compute (N, W) directly from distinct positive-mass pairs."""
    total = tree.subtree_masses(p)
    support = [x for x in p if p[x]]
    numerator = denominator = F(0)
    for x, y in combinations(support, 2):
        if metric == "path":
            distance = tree.distance[x, y]
        elif metric == "root":
            distance = anchored_distance(tree, x, y, tree.root)
        elif metric == "averaged":
            distance = sum(p[z] * anchored_distance(tree, x, y, z) for z in support)
        else:
            raise ValueError(metric)
        weight = p[x] * p[y] * distance
        denominator += weight
        if (x, y) in tree.sides:
            i, j = tree.sides[x, y]
            numerator += weight * evenness(total[i], total[j])
    return numerator, denominator


def edge_sums(tree, p):
    """Independent bottom-up calculation of (N, W) for the raw path distance."""
    mass, moment = {}, {}
    numerator = denominator = F(0)
    for node in sorted(tree.parent, key=lambda x: len(tree.path[x]), reverse=True):
        parts = []
        for child in tree.children[node]:
            s = mass[child]
            m = moment[child] + tree.length[child] * s
            denominator += tree.length[child] * s * (1 - s)
            if s:
                parts.append((s, m))
        for (a, ma), (b, mb) in combinations(parts, 2):
            numerator += (a * mb + b * ma) * evenness(a, b)
        mass[node] = p.get(node, 0) + sum(s for s, _ in parts)
        moment[node] = sum(m for _, m in parts)
    return numerator, denominator


def ratio(sums):
    numerator, denominator = sums
    return numerator / denominator if denominator else F(0)


def fork(inner=1, length=1):
    # A=root's first child, B and C the children of the interior node v.
    return Tree({"r": None, "A": "r", "v": "r", "B": "v", "C": "v"},
                {"A": 1, "v": inner, "B": length, "C": length})


def star(rare_length=1):
    return Tree({"r": None, "A": "r", "B": "r", "C": "r"},
                {"A": 1, "B": 1, "C": rare_length})


def check_examples():
    p = normalize({"A": 4, "B": 3, "C": 1})
    for length in (1, 2, 4, 15):
        tree = fork(length=length)
        path_deficit = F(3 * length, 4 * (11 * length + 16))
        averaged_deficit = F(3 * (1 + 2 * length), 140 * (1 + length))
        assert ratio(pair_sums(tree, p, "path")) == 1 - path_deficit
        assert ratio(pair_sums(tree, p, "averaged")) == 1 - averaged_deficit

    tree = fork(length=2)
    with_stem = Tree(dict(tree.parent, r="above", above=None), dict(tree.length, r=1))
    assert ratio(pair_sums(tree, p, "root")) == F(89, 92)
    assert ratio(pair_sums(with_stem, p, "root")) == F(143, 148)
    for metric in ("path", "averaged"):
        assert pair_sums(tree, p, metric) == pair_sums(with_stem, p, metric)

    for t in (F(1, 10), F(1, 1000), F(1, 10**7)):
        p = {"A": (1 - t) / 2, "B": (1 - t) / 2, "C": t}
        expected = 1 - 4 * t * (1 - 3 * t)**2 / ((1 + 3 * t) * (1 + t)**2)
        assert ratio(pair_sums(star(), p, "path")) == expected
        assert 1 - ratio(pair_sums(fork(), p, "path")) < 3 * t
        stretched = star(1 / t)
        assert abs(ratio(pair_sums(stretched, p, "path")) - F(1, 3)) < 8 * t
        for exponent in (1, 3):
            assert 1 - ratio(pair_sums(star(t**-exponent), p, "averaged")) < 10 * t
        for metric in ("path", "averaged"):
            assert ratio(pair_sums(stretched, normalize({"A": 1, "B": 1}), metric)) == 1

    p = normalize({"A": 2, "B": 1, "C": 1})
    for t in (F(1), F(1, 1000), F(1, 10**7)):
        for metric in ("path", "averaged"):
            assert ratio(pair_sums(fork(inner=t), p, metric)) == 1
    assert ratio(pair_sums(star(), p, "path")) == F(41, 45)
    assert ratio(pair_sums(star(), p, "averaged")) == F(221, 243)


def random_mass(rng, nodes):
    weights = {x: rng.randrange(0, 5) if rng.random() < 0.6 else 0 for x in nodes}
    if not any(weights.values()):
        weights[rng.choice(nodes)] = 1
    return normalize(weights)


def check_random(seed=702, trials=450):
    rng = Random(seed)
    for _ in range(trials):
        nodes = list(range(rng.randrange(2, 13)))
        parent = {0: None, **{x: rng.randrange(x) for x in nodes[1:]}}
        tree = Tree(parent, {x: F(rng.randint(1, 20), rng.randint(1, 7)) for x in nodes[1:]})
        p, q = random_mass(rng, nodes), random_mass(rng, nodes)
        raw = pair_sums(tree, p, "path")
        assert edge_sums(tree, p) == raw
        averaged = pair_sums(tree, p, "averaged")
        assert averaged[1] == (1 - sum(w**3 for w in p.values())) / 3
        for suppress, retain_root in ((False, True), (True, True), (True, False)):
            reduced = tree.reduced(p, suppress, retain_root)
            assert pair_sums(reduced, p, "path") == raw
            assert pair_sums(reduced, p, "averaged") == averaged

        anchor = rng.choice(nodes)
        others = random_mass(rng, [x for x in nodes if x != anchor])
        epsilon = F(1, rng.randint(6, 500))
        concentrated = {x: epsilon * weight for x, weight in others.items()}
        concentrated[anchor] = 1 - epsilon
        for metric in ("path", "averaged"):
            assert ratio(pair_sums(tree, {anchor: F(1)}, metric)) == 0
            assert ratio(pair_sums(tree, concentrated, metric)) <= 5 * epsilon

        delta = sum(abs(p.get(x, 0) - q.get(x, 0)) for x in nodes)
        diameter = max(tree.distance.values())
        raw_q = pair_sums(tree, q, "path")
        assert abs(raw[1] - raw_q[1]) <= diameter * delta
        assert abs(raw[0] - raw_q[0]) <= 5 * diameter * delta
        if raw_q[1]:
            assert abs(ratio(raw) - ratio(raw_q)) <= 6 * diameter * delta / raw_q[1]
        averaged_q = pair_sums(tree, q, "averaged")
        assert abs(averaged[0] - averaged_q[0]) <= 21 * delta / 4
        assert abs(averaged[1] - averaged_q[1]) <= delta
        if averaged_q[1]:
            assert abs(ratio(averaged) - ratio(averaged_q)) <= 25 * delta / (4 * averaged_q[1])


if __name__ == "__main__":
    check_examples()
    check_random()
    print("Passed exact examples and 450 random trees (seed 702).")
