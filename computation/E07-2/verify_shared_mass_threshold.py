"""Exact shared-missing-mass threshold for the two unit-edge example trees."""

from fractions import Fraction as F

from verify_single_clone_examples import (
    bernstein_nonnegative,
    common_denominator,
    endpoints,
    power_coefficients,
)


A, B = F(2, 3), F(3, 4)
LOW_A = ("A", F(1), False)  # Large old leaf, new edge length tending to infinity.
HIGH_B = ("B", F(0), True)  # On the small-leaf edge, both terminal lengths tend to zero.
COEFFICIENTS = (15, -331, -3373, -7345, -3462, 288)


def polynomial(e):
    return sum(c * e**i for i, c in enumerate(COEFFICIENTS))


def certify_positive(rows):
    # Each column is a polynomial on an equally spaced grid, including both ends.
    # Nonnegative Bernstein coefficients and positive endpoints imply strict positivity.
    for key in rows[0]:
        values = [row[key] for row in rows]
        assert values[0] > 0 and values[-1] > 0
        assert bernstein_nonnegative(power_coefficients(values)), key


def certify_below_and_near_crossing():
    lo, hi = F(33, 1000), F(34, 1000)
    rows = []
    # Each tree has degree <=11 after multiplication by its positive common
    # denominator (degree <=9). Degree 22 also bounds every cross-tree difference.
    for j in range(23):
        e = lo * j / 22
        left, right = endpoints(A, e), endpoints(B, e)
        factor = common_denominator(A, e) * common_denominator(B, e)
        rows.append({(i, k): (v - w) * factor
                     for i, v in left.items() for k, w in right.items()})
    certify_positive(rows)

    # On this interval the two indicated extreme candidates are unique.
    for mass, active, sign in ((A, LOW_A, 1), (B, HIGH_B, -1)):
        rows = []
        for j in range(12):
            e = lo + (hi - lo) * j / 11
            values = endpoints(mass, e)
            factor = sign * common_denominator(mass, e)
            rows.append({k: factor * (v - values[active])
                         for k, v in values.items() if k != active})
        certify_positive(rows)


def certify_crossing_formula():
    # For all 0 <= e < 1 the difference between these two feasible limits is
    # (1-e)P(e) / [36(1+2e)(3+e)(1+3e)^2]. Clearing the two previous
    # denominators gives polynomials of degree <=26, so 27 checks prove identity.
    for j in range(27):
        e = F(j, 27)
        margin = endpoints(A, e)[LOW_A] - endpoints(B, e)[HIGH_B]
        factor = 36 * (1 + 2*e) * (3 + e) * (1 + 3*e)**2
        assert margin * factor == (1 - e) * polynomial(e)

    # The positive e^4 term of P' is dominated by its negative e^3 term on [0,1].
    derivative = [i * c for i, c in enumerate(COEFFICIENTS) if i]
    assert all(c < 0 for c in derivative[:3])
    assert derivative[3] < 0 < derivative[4] and derivative[3] + derivative[4] < 0
    lo, hi = F(332344271269, 10**13), F(332344271270, 10**13)
    assert F(33, 1000) < lo < hi < F(34, 1000)
    assert polynomial(lo) > 0 > polynomial(hi)
    return lo, hi


if __name__ == "__main__":
    certify_below_and_near_crossing()
    low, high = certify_crossing_formula()
    print(f"First and only threshold lies strictly between {low} and {high}.")
    print("Below it all true gaps are positive. At it only unattained limits meet.")
    print("Above it finite legal grafts can reverse the ranking, for every mass < 1.")
