"""Recompute E07-1 examples from the arithmetic right-hand side of (0.9)."""

from math import fsum, inf, isclose, log
from random import Random


def evenness(masses, q):
    masses = [x for x in masses if x > 0]
    if len(masses) < 2:
        return 1.0
    total = fsum(masses)
    p = [x / total for x in masses]
    if q == 1:
        entropy = -fsum(x * log(x) for x in p)
    else:
        entropy = log(fsum(x**q for x in p)) / (1 - q)
    return entropy / log(len(p))


def score(parent, length, mass, q=1):
    """Node 0 is the root. Parent indices precede their children."""
    size = len(parent)
    depth = [0.0] * size
    children = [[] for _ in parent]
    ancestors = [[0]]
    for node in range(1, size):
        father = parent[node]
        children[father].append(node)
        depth[node] = depth[father] + length[node]
        ancestors.append(ancestors[father] + [node])
    edges = range(1, size)
    branch = list(mass)
    for child in reversed(edges):
        branch[parent[child]] += branch[child]
    mean_depth = fsum(length[e] * branch[e] for e in edges)
    if not mean_depth:
        return 1.0

    # On each open depth interval all crossing branches and their sizes are fixed.
    splits = sorted(set(depth))
    sections = []
    for left, right in zip(splits, splits[1:]):
        direct = [0.0] * size
        crossing = [[] for _ in parent]
        for e in edges:
            if depth[parent[e]] <= left < depth[e] and branch[e] > 0:
                direct[parent[e]] += branch[e]
                for j in ancestors[parent[e]]:
                    crossing[j].append(branch[e])
        sections.append((right - left, direct, [evenness(x, q) for x in crossing]))

    numerator = 0.0
    for k, outgoing in enumerate(children):
        weight = fsum(length[e] * branch[e] for e in outgoing)
        if not weight:
            continue
        for j in ancestors[k]:
            start = 2 * depth[k] - depth[j]
            stop = start + length[j] if j else inf
            ancestor_weight = fsum(
                branch[e] * max(0.0, min(depth[e], stop) - max(depth[k], start))
                for e in outgoing
            )
            if ancestor_weight:
                integral = fsum(width * direct[k] * local[j]
                                for width, direct, local in sections)
                numerator += ancestor_weight * integral / weight
    return numerator / mean_depth


def check(value, expected):
    assert isclose(value, expected, abs_tol=2e-12, rel_tol=2e-12), (value, expected)


def examples():
    eps = 1e-18
    kappa = log(2) / log(3)
    star = [-1, 0, 0, 0]
    binary = [-1, 0, 0, 2, 2]
    for q in (1, 2):
        for ell in (0.125, 1, 4):
            value = score(star, [0, 1, 1, ell], [0, (1-eps)/2, (1-eps)/2, eps], q)
            check(1 - value, min(1, ell) * (1 - kappa))
            for t in (0.001, 0.1, 0.375):
                common = (1 - t) / 2
                local = evenness([common, common, t], q)
                expected = 1 - min(1, ell) * (1 - local) / (1 - t + ell*t)
                check(score(star, [0, 1, 1, ell], [0, common, common, t], q), expected)
        for lower in (0.125, 1, 4, 100):
            value = score(binary, [0, 1, 1, lower, lower],
                          [0, (1-eps)/2, 0, (1-eps)/2, eps], q)
            check(1 - value, lower / (2 + lower))
            for t in (0.001, 0.1, 0.375):
                common = (1 - t) / 2
                upper_score = evenness([common, common + t], q)
                lower_score = evenness([common, t], q)
                lower_weight = lower * (common + t)
                expected = (upper_score + lower_weight * lower_score) / (1 + lower_weight)
                check(score(binary, [0, 1, 1, lower, lower], [0, common, 0, common, t], q),
                      expected)
        cherry = [-1, 0, 0]
        for root_share in (0.25, 0.875):
            child_share = 1 - root_share
            value = score(cherry, [0, 1, 1], [root_share, child_share/4, 3*child_share/4], q)
            check(value, evenness([1, 3], q))
        check(score(cherry, [0, 1, 1], [0, 1-eps, eps], q), 0)
        check(score(cherry, [0, 1, 1], [0, 1, 0], q), 1)
        check(score(cherry, [0, 1, 1], [1-eps, eps*(1-eps), eps**2], q), 0)
        check(score(cherry, [0, 1, 1], [1, 0, 0], q), 1)

    a, b, delta = 0.25, 0.75, 0.125
    g = evenness([a, b], 1)
    lengths = [0, 2, 1, 1, delta]
    before = score(binary, lengths, [0, (1-eps)*a, 0, (1-eps)*b, eps])
    keep = score(binary, lengths, [0, a, 0, b, 0])
    after = score([-1, 0, 0], [0, 2, 2], [0, a, b])
    check(after, g)
    check(keep - after, b * (1-g) / 2)
    check(keep - before, delta * (b + a*g*(1-kappa)) / 2)
    print(f"Three-leaf signed jump: {after-before:.9f}")

    # Two depth-n arms. Nodes 2,...,n on the second arm each carry a rare twig.
    for n in (4, 16, 64):
        a, eta = 1/n**2, 1/n**2
        b = 1 - a
        parent = [-1, 0, 0] + list(range(2, n+1)) + list(range(2, n+1))
        lengths = [0, n] + [1]*n + [eta]*(n-1)
        mass = [0, a*(1-eps)] + [0]*(n-1) + [b*(1-eps)] + [eps/(n-1)]*(n-1)
        before = score(parent, lengths, mass)
        keep = score(parent, lengths, [0, a] + [0]*(n-1) + [b] + [0]*(n-1))
        after = score([-1, 0, 0], [0, n, n], [0, a, b])
        check(keep - after, b * (1-1/n) * (1-after))
        assert -2e-12 <= keep-before <= (n-1)*eta/n + 2e-12
        print(f"Signed jump with {n-1} rare twigs: {after-before:.9f}")


def rooted_sections(parent, length, mass):
    """Build edge masses by path membership, independently of score's bottom-up sums."""
    paths = [[]]
    for e in range(1, len(parent)):
        paths.append(paths[parent[e]] + [e])
    depth = [fsum(length[e] for e in path) for path in paths]
    below = [fsum(m for path, m in zip(paths, mass) if e in path) for e in range(len(paths))]
    cuts = sorted(set(depth))
    sections = []
    for lo, hi in zip(cuts, cuts[1:]):
        crossing = [e for e in range(1, len(parent)) if depth[parent[e]] <= lo < depth[e]]
        sections.append((lo, hi, crossing))
    return paths, depth, below, sections


def projected_jump(parent, length, mass, q):
    """Evaluate the oriented-section g formula. Every pre-limit edge has positive mass."""
    paths, depth, below, sections = rooted_sections(parent, length, mass)
    mean_depth = fsum(d * m for d, m in zip(depth, mass))
    jumps, direct_weights = [], []
    affected_length = affected_mass = 0.0
    for lo, hi, crossing in sections:
        gains = []
        for j in range(len(parent)):
            under = [e for e in crossing if j == 0 or j in paths[parent[e]]]
            n = len(under)
            survivors = [below[e] for e in under if below[e] > 0]
            r = len(survivors)
            gain = 0.0
            if r == 1 and n > 1:
                gain = 1.0
            if 2 <= r < n:
                gain = evenness(survivors, q) * (1 - log(r) / log(n))
            gains.append(gain)
        jumps.append(gains)
        direct = [0.0] * len(parent)
        for e in crossing:
            direct[parent[e]] += below[e]
        direct_weights.append(direct)
        if any(below[e] == 0 for e in crossing):
            affected_length += hi - lo
            affected_mass += (hi - lo) * fsum(direct)

    numerator = 0.0
    for k, path in enumerate(paths):
        # Integrate S_k over the ancestor windows by intersecting depth intervals.
        strips = [(lo, hi, direct_weights[i][k]) for i, (lo, hi, _) in enumerate(sections)]
        weight = fsum((hi - lo) * s for lo, hi, s in strips)
        if weight == 0:
            continue
        for j in [0] + path:
            start = 2 * depth[k] - depth[j]
            end = start + length[j] if j else inf
            ancestor = fsum(s * max(0, min(end, hi) - max(start, lo)) for lo, hi, s in strips)
            local = fsum((hi - lo) * s * jumps[i][j] for i, (lo, hi, s) in enumerate(strips))
            numerator += ancestor * local / weight
    return numerator / mean_depth, affected_mass / mean_depth, min(1, affected_length / mean_depth)


def longitudinal(parent, length, mass):
    _, depths, below, sections = rooted_sections(parent, length, mass)
    numerator = 0.0
    for lo, hi, crossing in sections:
        positive = [below[e] for e in crossing if below[e] > 0]
        total = fsum(positive)
        numerator -= (hi - lo) * fsum(s * log(s / total) for s in positive)
    return numerator / fsum(d * m for d, m in zip(depths, mass))


def reduced(parent, length, mass, suppress):
    """Prune zero clades and optionally suppress zero-self-mass unary vertices. Keep the root."""
    _, _, below, _ = rooted_sections(parent, length, mass)
    surviving_children = [0] * len(parent)
    for e in range(1, len(parent)):
        surviving_children[parent[e]] += int(below[e] > 0)
    kept = {0: 0}
    new_parent, new_length, new_mass = [-1], [0], [mass[0]]
    for e in range(1, len(parent)):
        if not below[e] or (suppress and not mass[e] and surviving_children[e] == 1):
            continue
        ancestor, distance = parent[e], length[e]
        while ancestor not in kept:
            distance += length[ancestor]
            ancestor = parent[ancestor]
        kept[e] = len(new_parent)
        new_parent.append(kept[ancestor])
        new_length.append(distance)
        new_mass.append(mass[e])
    return new_parent, new_length, new_mass


def random_trees():
    rng = Random(701)
    eps = 1e-18
    contractions = 0
    for _ in range(400):
        size = rng.randint(4, 16)
        parent = [-1, 0, 0] + [rng.randrange(k) for k in range(3, size)]
        length = [0] + [rng.randint(1, 12) / 4 for _ in parent[1:]]
        leaves = [k for k in range(size) if k not in parent]
        vanished, retained = rng.sample(leaves, 2)
        base = [rng.randint(1, 9) if k in leaves or rng.random() < 0.45 else 0
                for k in range(size)]
        keep = [rng.random() < 0.65 for _ in parent]
        keep[vanished], keep[retained] = False, True
        alive = sum(x for x, flag in zip(base, keep) if flag)
        lost = sum(base) - alive
        mass = [x / alive if flag else 0 for x, flag in zip(base, keep)]
        before = [(1 - eps) * m if flag else eps * x / lost
                  for m, flag, x in zip(mass, keep, base)]
        pruned = reduced(parent, length, mass, suppress=False)
        compressed = reduced(parent, length, mass, suppress=True)
        contractions += len(pruned[0]) - len(compressed[0])
        for q in (1, 2):
            observed = score(*pruned, q) - score(parent, length, before, q)
            expected, mass_bound, length_bound = projected_jump(parent, length, mass, q)
            check(observed, expected)
            assert -2e-12 <= expected <= mass_bound + 2e-12
            assert mass_bound <= length_bound + 2e-12
        h = longitudinal(*pruned)
        check(h, longitudinal(parent, length, before))
        check(h, longitudinal(*compressed))
    assert contractions > 0
    print(f"400 random trees; 800 jump and bound checks; {contractions} unary vertices suppressed.")


if __name__ == "__main__":
    examples()
    random_trees()
    print("All E07-1 checks passed.")
