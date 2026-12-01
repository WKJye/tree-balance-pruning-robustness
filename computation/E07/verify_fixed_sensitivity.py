"""Numerical cross-checks for the fixed-topology identities, using only stdlib."""

from itertools import product
from math import fsum, isclose, log
from random import Random


def divergence(q, p):
    return fsum(a * log(a / b) for a, b in zip(q, p) if a > 0)


def normalize(weights):
    total = sum(weights)
    return tuple(x / total for x in weights)


def tv(p, q):
    return fsum(abs(x - y) for x, y in zip(p, q)) / 2


def h(x):
    return -fsum(a * log(a) for a in (x, 1 - x) if a)


def omega(t, min_degree):
    x = min(t, 1 - 1 / min_degree)
    return (h(x) + x * log(min_degree - 1)) / log(min_degree)


def state(parent, p):
    """Parents precede children; the root has index 0 and dummy parent -1."""
    children = [[] for _ in p]
    subtree = list(p)
    for i in reversed(range(1, len(p))):
        v = parent[i]
        children[v].append(i)
        subtree[v] += subtree[i]
    m = [fsum(subtree[c] for c in group) for group in children]
    depth = [0] * len(p)
    splits = []
    for v, group in enumerate(children):
        splits.append([subtree[c] / m[v] for c in group] if m[v] else [])
        for c in group:
            depth[c] = depth[v] + 1
    b = sum(m)
    # Evaluate the numerator using x log x to avoid using gradient code.
    def xlogx(x):
        return x * log(x) if x else 0.0

    a = fsum(
        (xlogx(m[v]) - fsum(xlogx(subtree[c]) for c in group)) / log(len(group))
        for v, group in enumerate(children) if len(group) >= 2
    )
    return children, subtree, m, depth, splits, b, a / b


def gradient(state_p):
    children, _, _, depth, splits, b, j = state_p
    path = [0.0] * len(children)
    for v, group in enumerate(children):
        for index, c in enumerate(group):
            step = -log(splits[v][index]) / log(len(group)) if len(group) >= 2 else 0
            path[c] = path[v] + step
    return [(x - j * d) / b for x, d in zip(path, depth)]


def check_pair(p, q, sp, sq):
    children, subtree, _, depth, rp, bp, jp = sp
    _, subtree_q, mq, _, rq, bq, jq = sq
    g = gradient(sp)
    remainder = fsum(
        mq[v] * divergence(rq[v], rp[v]) / log(len(group))
        for v, group in enumerate(children) if len(group) >= 2 and mq[v]
    )
    first_order = bp * fsum(x * (b - a) for x, a, b in zip(g, p, q))
    assert isclose(bq * (jq - jp), first_order - remainder, abs_tol=2e-13)
    assert -1e-14 <= remainder <= divergence(q, p) / log(2) + 2e-13
    occupation_tv = tv([x / bp for x in subtree[1:]], [x / bq for x in subtree_q[1:]])
    overlap = sum(d * min(a, b) for d, a, b in zip(depth, p, q))
    assert occupation_tv <= 1 - overlap / max(bp, bq) + 1e-13
    min_degree = min(len(group) for group in children if len(group) >= 2)
    assert abs(jq - jp) <= omega(occupation_tv, min_degree) + 1e-13


def main():
    # The root has three children, node 1 is binary and node 2 is unary.
    parent = (-1, 0, 0, 0, 1, 1, 2)
    references = [
        normalize((0,) + x)
        for x in product((1, 3), repeat=6)
    ]
    comparisons = [
        normalize((0,) + x)
        for x in product((0, 2), repeat=6) if any(x)
    ]
    ps = [(p, state(parent, p)) for p in references]
    qs = [(q, state(parent, q)) for q in comparisons]
    for p, sp in ps:
        for q, sq in qs:
            check_pair(p, q, sp, sq)

    # The most extreme feasible transfer on a fixed positive support.
    for p, sp in ps:
        g = gradient(sp)
        source = min(range(1, len(p)), key=g.__getitem__)
        target = max(range(1, len(p)), key=g.__getitem__)
        q = list(p)
        t = 1e-6
        q[target] += t
        q[source] -= t
        observed = (state(parent, q)[-1] - sp[-1]) / t
        assert isclose(observed, g[target] - g[source], abs_tol=3e-5)

    # The active split at the root is ternary. The reference branch at node 1
    # is nonempty; transfer half of the new mass to the second child of node 1
    # and half to the entirely empty subtree rooted at node 2.
    p = (0, 0, 0, 0, 1, 0, 0)
    q = (0, 0, 0, 0, 0, .5, .5)
    def change(t):
        pt = [(1 - t) * a + t * b for a, b in zip(p, q)]
        return state(parent, pt)[-1] - state(parent, p)[-1]

    t = 1e-5
    coeff = (.5 / log(2) + .5 / log(3)) / 2
    # Differencing two step sizes cancels the linear-in-t term.
    measured = (2 * change(t) - change(2 * t)) / (2 * t * log(2))
    assert isclose(measured, coeff, abs_tol=1e-5)

    # Exercise different guaranteed minimum arities and equality on stars.
    rng = Random(20261127)
    extra = 0
    stars = 0
    for degree in (2, 3, 4, 8):
        parent = (-1,) + (0,) * degree + (1,) * (degree + 2) + (2,)
        for _ in range(60):
            p = normalize([0] + [rng.random() for _ in parent[1:]])
            q = normalize([0] + [rng.random() ** 3 for _ in parent[1:]])
            check_pair(p, q, state(parent, p), state(parent, q))
            extra += 1
        parent = (-1,) + (0,) * degree
        p = (0, 1) + (0,) * (degree - 1)
        for radius in (0, .01, .1, .4, .5, .7, 1):
            x = min(radius, 1 - 1 / degree)
            q = (0, 1 - x) + (x / (degree - 1),) * (degree - 1)
            assert isclose(state(parent, q)[-1] - state(parent, p)[-1],
                           omega(radius, degree), abs_tol=1e-14)
            stars += 1
    print(f"{len(ps)*len(qs)} mixed-degree comparisons, {len(ps)} gradient directions, "
          f"and one singular coefficient verified (observed {measured:.7f}, expected {coeff:.7f}). "
          f"Checked {extra} unequal-degree pairs and {stars} cases of equality on stars.")


if __name__ == "__main__":
    main()
