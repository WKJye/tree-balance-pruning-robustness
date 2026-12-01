"""Finite multinomial checks for the fixed-tree sampling theorems. Standard library."""
from fractions import Fraction
from math import comb, factorial, fsum, isclose, log, prod


# Root r has children a, b; internal clone b has children c, d, e.
# Inputs follow the order r, a, b, c, d, e.
DEPTH = (0, 1, 1, 2, 2, 2)
BALANCED = (2, 9, 3, 2, 2, 2)
UNBALANCED = (2, 7, 3, 3, 1, 4)


def local_child_masses(weights):
    return ((weights[1], sum(weights[2:])), weights[3:])


def entropy_mass(masses):
    total = sum(masses)
    return fsum(x * log(total / x) for x in masses if x) / log(len(masses))


def score(weights):
    denominator = sum(w * d for w, d in zip(weights, DEPTH))
    numerator = fsum(entropy_mass(s) for s in local_child_masses(weights))
    return numerator / denominator if denominator else 0.0


def count_vectors(total, cells):
    if cells == 1:
        yield (total,)
        return
    for k in range(total + 1):
        for tail in count_vectors(total - k, cells - 1):
            yield (k,) + tail


def local_residual(counts, true_weights):
    """N times K_N, on the count rather than frequency scale."""
    parts = []
    for observed, true in zip(local_child_masses(counts), local_child_masses(true_weights)):
        total = sum(observed)
        for x, t in zip(observed, true):
            if x:
                parts.append(x * log(x * sum(true) / (total * t)) / log(len(true)))
    return fsum(parts)


def expected_xlogx(n, p):
    """E[X log X] for a Bin(n,p) variate, summing relative to its mode."""
    if p == 0 or n == 0:
        return 0.0
    if p == 1:
        return n * log(n)
    mode = min(n, int((n + 1) * p))
    terms = [0.0] * (n + 1)
    terms[mode] = 1.0
    for k in range(mode, n):
        terms[k + 1] = terms[k] * (n - k) / (k + 1) * p / (1 - p)
    for k in range(mode, 0, -1):
        terms[k - 1] = terms[k] * k / (n - k + 1) * (1 - p) / p
    return fsum(k * log(k) * terms[k] for k in range(1, n + 1)) / fsum(terms)


def expected_twice_residual(n, true_weights):
    result = []
    for masses in local_child_masses(true_weights):
        s = [x / sum(true_weights) for x in masses]
        m = sum(s)
        split = fsum(expected_xlogx(n, x) - n * x * log(x / m) for x in s)
        result.append(2 * (split - expected_xlogx(n, m)) / log(len(s)))
    return fsum(result)


def check_enumeration(n, true_weights):
    total = sum(true_weights)
    root_split, inner_split = local_child_masses(true_weights)
    a, b = (log(sum(root_split) / x, 2) for x in root_split)
    branch_scores = (0.0, a, b, *(b + log(sum(inner_split) / x, 3) for x in inner_split))
    true_score = score(true_weights)
    h = [s - true_score * d for s, d in zip(branch_scores, DEPTH)]
    assert abs(fsum(w * x for w, x in zip(true_weights, h)) / total) < 1e-12
    all_ways = 0
    weighted_residual = []
    weighted_score = []
    for counts in count_vectors(n, len(true_weights)):
        ways = factorial(n) // prod(factorial(c) for c in counts)
        ways *= prod(w**c for w, c in zip(true_weights, counts))
        all_ways += ways
        delta = fsum(x * c for c, x in zip(counts, h))
        depth = sum(d * c for c, d in zip(counts, DEPTH))
        residual = local_residual(counts, true_weights)
        observed = score(counts)
        assert isclose(delta - depth * (observed - true_score), residual, abs_tol=1e-12)
        weighted_residual.append(ways * 2 * residual)
        weighted_score.append(ways * observed)
    assert all_ways == total**n
    residual_mean = fsum(weighted_residual) / all_ways
    assert isclose(residual_mean, expected_twice_residual(n, true_weights), abs_tol=1e-11)
    print(f"N={n}, p={true_weights}/{total}, states={comb(n + 5, 5)}, "
          f"E[Jhat]={fsum(weighted_score) / all_ways:.9f}, E[2N K]={residual_mean:.9f}")


def check_cross_covariance(true_weights):
    # Each branch vector is 1_{child} - q(child) * 1_{strict descendant}.
    categories = range(6)
    root_events = ({1}, {2, 3, 4, 5})
    inner_events = ({3}, {4}, {5})

    def branch_vectors(events):
        descendants = set.union(*events)
        total = sum(true_weights[i] for i in descendants)
        for event in events:
            q = Fraction(sum(true_weights[i] for i in event), total)
            yield [int(i in event) - q * int(i in descendants) for i in categories]

    for a in branch_vectors(root_events):
        for b in branch_vectors(inner_events):
            assert sum(w * u * v for w, u, v in zip(true_weights, a, b)) == 0


def check_bias_coefficient(true_weights):
    p = [w / sum(true_weights) for w in true_weights]
    base = score(p)
    mean_depth = sum(w * d for w, d in zip(p, DEPTH))
    # Perturb along each possible centered single-observation vector.
    step = 1e-3
    half_hessian_trace = 0.0
    covariance_term = 0.0
    for i, weight in enumerate(p):
        direction = [int(j == i) - w for j, w in enumerate(p)]
        def shifted(multiplier):
            return score([w + multiplier * step * u for w, u in zip(p, direction)])

        m2, m1, p1, p2 = (shifted(t) for t in (-2, -1, 1, 2))
        half_hessian_trace += weight * (-p2 + 16*p1 - 30*base + 16*m1 - m2) / (24 * step**2)
        derivative = (-p2 + 8*p1 - 8*m1 + m2) / (12 * step)
        covariance_term += weight * derivative * (DEPTH[i] - mean_depth) / mean_depth
    expected = -(1 / log(2) + 2 / log(3)) / (2 * mean_depth) - covariance_term
    assert isclose(half_hessian_trace, expected, abs_tol=2e-7)
    print(f"Mixed tree N*(E[Jhat]-J) limit, finite-difference check = "
          f"{half_hessian_trace:.7f} (formula {expected:.7f})")


if __name__ == "__main__":
    for weights in [BALANCED, UNBALANCED]:
        check_enumeration(8, weights)
        check_cross_covariance(weights)
        check_bias_coefficient(weights)
    for n in [16, 64, 256, 1024]:
        print(f"N={n}, balanced mixed tree E[2N Bhat (1-Jhat)]="
              f"{expected_twice_residual(n, BALANCED):.9f}")
    print(f"Mixed-tree limiting mean = {1 / log(2) + 2 / log(3):.9f}")
    for n in [10, 100]:
        expected = fsum(comb(n, k) * entropy_mass((k, n - k)) / n
                        for k in range(n + 1)) / 2**n
        print(f"N={n}, two equal leaves E[Jhat]={expected:.9f}")
