"""Rebuild observed trees and check the pruning identities and two-point examples."""

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import count, product
from math import isclose, log, log2, prod
from random import Random


@dataclass(frozen=True)
class Node:
    label: int
    children: tuple["Node", ...] = ()


def xlog(x):
    return x * log(x) if x else 0.0


def tree_score(node, own):
    """Direct A, B computation on literal degrees, including all supplied children."""
    parts = [tree_score(child, own) for child in node.children]
    mass = sum(t[0] for t in parts)
    split = 0.0
    if len(parts) >= 2:
        split = (xlog(mass) - sum(xlog(t[0]) for t in parts)) / log(len(parts))
    return (
        own.get(node.label, 0) + mass,
        split + sum(t[1] for t in parts),
        mass + sum(t[2] for t in parts),
    )


def rebuild(node, own, suppress):
    """Prune empty children, then suppress selected zero-own unary points."""
    visible = []
    for child in node.children:
        survivor = rebuild(child, own, suppress)
        if survivor is not None:
            visible.append(survivor)
    if own.get(node.label, 0) == 0:
        if not visible:
            return None
        if len(visible) == 1 and node.label in suppress:
            return visible[0]
    return Node(node.label, tuple(visible))


def boundary_terms(node, own, suppress):
    """Independently accumulate G and U on the original tree by local probabilities."""
    summaries = [boundary_terms(child, own, suppress) for child in node.children]
    nonempty = [mass for mass, _, _ in summaries if mass > 0]
    descendants = sum(nonempty)
    gain = sum(part[1] for part in summaries)
    removed_mass = sum(part[2] for part in summaries)
    degree = len(node.children)
    surviving_degree = len(nonempty)
    if 2 <= surviving_degree < degree:
        entropy = -sum((w / descendants) * log(w / descendants) for w in nonempty)
        gain += descendants * entropy * (1 / log(surviving_degree) - 1 / log(degree))
    if surviving_degree == 1 and not own.get(node.label, 0) and node.label in suppress:
        removed_mass += descendants
    return own.get(node.label, 0) + descendants, gain, removed_mass


def close(actual, expected):
    assert isclose(actual, expected, rel_tol=1e-10, abs_tol=1e-10), (actual, expected)


def check_pruning():
    rng = Random(377267)
    counts = Counter()
    for case in range(1500):
        n = rng.randint(4, 30)
        children = [[] for _ in range(n)]
        for label in range(1, n):
            children[rng.randrange(label)].append(label)

        def build(label):
            return Node(label, tuple(build(child) for child in children[label]))

        tree = build(0)
        own = {i: rng.randrange(1, 6) for i in range(n) if rng.random() < 0.25}
        suppress = {i for i in range(n) if case % 2 or rng.random() < 0.5}
        kept = rebuild(tree, own, set())
        induced = rebuild(tree, own, suppress)
        if kept is None:
            continue
        _, a, b = tree_score(tree, own)
        _, ak, bk = tree_score(kept, own)
        _, ai, bi = tree_score(induced, own)
        _, g, u = boundary_terms(tree, own, suppress)
        close(ak, a + g)
        close(bk, b)
        close(ai, a + g)
        close(bi, b - u)
        if bi == 0:
            continue
        close(ai / bi - a / b, (g + (a / b) * u) / (b - u))
        counts["ratios"] += 1
        counts["both"] += int(g > 0 and u > 0)
        counts["positive_internal"] += int(any(children[i] for i in own))
    assert min(counts.values()) > 50
    return counts


def fork_factory():
    labels = count(-1, -1)

    def fork(left, right):
        return Node(next(labels), (left, right))

    return fork


def balanced(nodes, fork):
    if len(nodes) == 1:
        return nodes[0]
    mid = len(nodes) // 2
    return fork(balanced(nodes[:mid], fork), balanced(nodes[mid:], fork))


def paired_models(h, k):
    """The two different topologies sharing a full leaf list and all weights."""
    r = 2**h
    rare = [Node(i) for i in range(r, r + r * k)]
    common = [Node(i) for i in range(r)]
    fork = fork_factory()
    sparse_graft = [fork(common[0], balanced(rare, fork)), *common[1:]]
    first = balanced(sparse_graft, fork)
    distributed = []
    for j, tip in enumerate(common):
        chain = tip
        for leaf in reversed(rare[j * k : (j + 1) * k]):
            chain = fork(leaf, chain)
        distributed.append(chain)
    return first, balanced(distributed, fork)


def observed_shape(node, detected):
    if not node.children:
        return str(node.label) if node.label in detected else None
    children = [observed_shape(c, detected) for c in node.children]
    visible = sorted(s for s in children if s is not None)
    if not visible:
        return None
    if len(visible) == 1:
        return visible[0]
    return "(" + ",".join(visible) + ")"


def check_examples():
    star = Node(-1, (Node(0), Node(1), Node(2)))
    boundary = {0: 0.5, 1: 0.5}
    _, a, b = tree_score(star, boundary)
    _, g, u = boundary_terms(star, boundary, set())
    close(a / b, log(2) / log(3))
    close(g / b, 1 - log(2) / log(3))
    close(u, 0)
    for k, eps in product([1, 2, 5, 20], [0.0001, 0.03, 0.4]):
        _, chains = paired_models(1, k)
        own = {i: (1 - eps) / 2 if i < 2 else eps / (2 * k) for i in range(2 + 2 * k)}
        _, a, b = tree_score(chains, own)
        h2 = -eps * log2(eps) - (1 - eps) * log2(1 - eps)
        close(a / b, (1 + h2 + eps * log2(k)) / (k + 1 - eps * (k - 1) / 2))
    for h, k in product([1, 2, 3], [1, 4, 12]):
        first, second = paired_models(h, k)
        r = 2**h
        q = dict.fromkeys(range(r), 1 / r)
        for model, expected in [(first, h / (h + 1 / r)), (second, h / (h + k))]:
            _, a, b = tree_score(model, q)
            close(a / b, expected)


def check_sharp_height_bound():
    for height, degree in product([1, 2, 5, 12], [2, 3, 6, 13]):
        labels = count(2)
        tips = []
        for retained in range(2):
            tip = Node(retained)
            for _ in range(height - 1):
                tip = Node(next(labels), (tip, Node(next(labels))))
            tips.append(tip)
        tips.extend(Node(next(labels)) for _ in range(degree - 2))
        root_label = next(labels)
        tree = Node(root_label, tuple(tips))
        own = {0: 0.5, 1: 0.5}
        induced = rebuild(tree, own, set(range(root_label)))
        _, a, b = tree_score(tree, own)
        _, ai, bi = tree_score(induced, own)
        close(ai / bi - a / b, 1 - log(2) / (height * log(degree)))


def check_observation():
    h, k, m = 2, 2, 3
    first, second = paired_models(h, k)
    r = 2**h
    rare_count = r * k
    eps = Fraction(1, 11)
    weights = [(1 - eps) / r] * r + [eps / rare_count] * rare_count
    no_rare_mass = Fraction()
    disagreement = Fraction()
    for sample in product(range(len(weights)), repeat=m):
        probability = prod(weights[i] for i in sample)
        detected = set(sample)
        shapes_match = observed_shape(first, detected) == observed_shape(second, detected)
        if max(sample) < r:
            assert shapes_match
            no_rare_mass += probability
        if not shapes_match:
            disagreement += probability
    assert no_rare_mass == (1 - eps) ** m
    assert 0 < disagreement <= 1 - no_rare_mass
    return len(weights) ** m, no_rare_mass, disagreement


if __name__ == "__main__":
    checks = check_pruning()
    check_examples()
    check_sharp_height_bound()
    outcomes, overlap, tv = check_observation()
    print(f"Pruning ratios checked: {checks['ratios']}; G,U both positive: {checks['both']}; "
          f"positive-own internal node: {checks['positive_internal']}")
    print("Star, 12 positive-mass binary chains, and 9 equal-weight-list pairs verified.")
    print("Sharp structural bound attained for 16 height and maximum-degree pairs.")
    print(f"Enumerated {outcomes} observation sequences; no rare label: {overlap}; "
          f"total variation of the two data laws: {tv}")
