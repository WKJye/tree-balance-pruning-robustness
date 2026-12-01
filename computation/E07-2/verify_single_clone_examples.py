"""Sharp B* ranges for two observed unit-length leaves and one hidden pendant leaf."""

from fractions import Fraction as F
from math import comb

from verify_balance import Tree, pair_sums, ratio


def balance(x, y):
    return 4 * x * y / (x + y)**2


def root_score(u, v, e, t_ab):
    # t_ij = 2 d(i,j) / triangle perimeter. The two observed edges have length 1.
    t_az = t_bz = 1 - t_ab / 2
    ab = u * v * (u + v + e * t_ab)
    az = u * e * (u + e + v * t_az)
    bz = v * e * (v + e + u * t_bz)
    return (ab * balance(u, v) + az * balance(u, e) + bz * balance(v, e)) / (ab + az + bz)


def side_score(x, y, e, t_xz, edge_fork):
    # x is on the side receiving the hidden leaf; y is the opposite observed leaf.
    w = (x + y) * (x + e) * (y + e)
    fraction = x * e * (x + e + y * t_xz) / w
    within = balance(x, e) if edge_fork else 0
    return (1 - fraction) * balance(x + e, y) + fraction * within


def endpoints(a, e):
    u, v = (1 - e) * a, (1 - e) * (1 - a)
    result = {}
    for t in (F(0), F(1)):
        result["root", t] = root_score(u, v, e, t)
        for name, x, y in (("A", u, v), ("B", v, u)):
            for edge_fork in (False, True):
                result[name, t, edge_fork] = side_score(x, y, e, t, edge_fork)
    return result


def geometry_checks(a, e):
    u, v = (1 - e) * a, (1 - e) * (1 - a)
    p = {"A": u, "B": v, "Z": e}
    for length in (F(1, 5), F(2), F(7)):
        root = Tree({"r": None, "A": "r", "B": "r", "Z": "r"},
                    {"A": 1, "B": 1, "Z": length})
        assert ratio(pair_sums(root, p, "averaged")) == root_score(u, v, e, 2 / (2 + length))
        for x, y in (("A", "B"), ("B", "A")):
            extension = Tree({"r": None, x: "r", y: "r", "Z": x},
                             {x: 1, y: 1, "Z": length})
            actual = ratio(pair_sums(extension, p, "averaged"))
            assert actual == side_score(p[x], p[y], e, length / (2 + length), False)
            offset = F(1, 3)  # distance between the attachment point and x
            fork = Tree({"r": None, "v": "r", x: "v", y: "r", "Z": "v"},
                        {"v": 1 - offset, x: offset, y: 1, "Z": length})
            actual = ratio(pair_sums(fork, p, "averaged"))
            assert actual == side_score(p[x], p[y], e, (length + offset) / (2 + length), True)


def common_denominator(a, e):
    u, v = (1 - e) * a, (1 - e) * (1 - a)
    w = (u + v) * (u + e) * (v + e)
    return w * (u + v)**2 * (u + e)**2 * (v + e)**2


def power_coefficients(values):
    """Newton forward interpolation at i/n; return coefficients in powers of x."""
    n = len(values) - 1
    coefficients = [F(0)] * (n + 1)
    basis = [F(1)]
    for k in range(n + 1):
        for j, value in enumerate(basis):
            coefficients[j] += values[0] * value
        values = [y - x for x, y in zip(values, values[1:])]
        # binomial(n*x,k+1) = binomial(n*x,k) * (n*x-k)/(k+1)
        following = [F(0)] * (len(basis) + 1)
        for j, value in enumerate(basis):
            following[j] -= value * k / (k + 1)
            following[j+1] += value * n / (k + 1)
        basis = following
    return coefficients


def bernstein_nonnegative(power):
    degree = len(power) - 1
    return all(sum(power[j] * F(comb(i, j), comb(degree, j)) for j in range(i + 1)) >= 0
               for i in range(degree + 1))


def certify(a, cap, low, high):
    # W times all three squared pair-mass denominators is positive. Multiplying
    # by it makes each endpoint score and each bound difference a degree <=11
    # polynomial: pair weights have degree <=3 and local numerators degree <=2.
    degree = 11
    grid = [cap * i / degree for i in range(degree + 1)]
    values = [endpoints(a, e) for e in grid]
    denominators = [common_denominator(a, e) for e in grid]
    denominator = power_coefficients(denominators)
    slopes = []
    for key in values[0]:
        numerator = power_coefficients([row[key] * d for row, d in zip(values, denominators)])
        assert bernstein_nonnegative([n - low*d for n, d in zip(numerator, denominator)])
        assert bernstein_nonnegative([high*d - n for n, d in zip(numerator, denominator)])
        slope = (numerator[1] - values[0][key] * denominator[1]) / (cap * denominator[0])
        slopes.append(slope)
        test = F(1, 13)
        actual = endpoints(a, cap*test)[key] * common_denominator(a, cap*test)
        assert actual == sum(c * test**i for i, c in enumerate(numerator))
    assert low in values[-1].values() and high in values[-1].values()
    assert min(slopes) == -4 and max(slopes) == 4 * (2*a - 1 - a*(1-a))
    print(f"a={a}, cap={cap}: [{low}, {high}], directional coefficients [{min(slopes)}, {max(slopes)}].")


if __name__ == "__main__":
    a, b = F(2, 3), F(3, 4)
    low_a, high_a = F(1260818878, 1477648619), F(6457, 7225)
    low_b, high_b = F(362747, 530000), F(65811557, 84831800)
    certify(a, F(1, 100), low_a, high_a)
    certify(b, F(1, 50), low_b, high_b)
    certify(a, F(1, 10), F(16, 25), F(19, 20))
    assert low_a > high_b
    geometry_checks(a, F(1, 10))
    geometry_checks(b, F(1, 50))
    # Attach the hidden tip to the large leaf of A or to the small leaf of B.
    # A new edge of length 2 and surviving distance 2 give t_xz = 1/2.
    e = F(1, 10)
    first = side_score((1-e)*a, (1-e)*(1-a), e, F(1, 2), False)
    e = F(1, 50)
    second = side_score((1-e)*(1-b), (1-e)*b, e, F(1, 2), False)
    assert (first, second) == (F(67, 100), F(2315691, 3020000))
    assert first < second and balance(a, 1-a) > balance(b, 1-b)
    print(f"Positive finite-length completions reverse the observed order: {first} < {second}.")
