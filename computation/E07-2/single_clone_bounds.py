"""Certified extrema of a SingleCloneModel using rational interval arithmetic."""

from dataclasses import dataclass
from fractions import Fraction
from heapq import heappop, heappush
from itertools import product
from numbers import Rational


class UncertainDenominator(ZeroDivisionError):
    """The current box does not separate a denominator from zero."""


@dataclass(frozen=True, slots=True)
class Interval:
    lo: Fraction
    hi: Fraction

    def __post_init__(self):
        object.__setattr__(self, "lo", Fraction(self.lo))
        object.__setattr__(self, "hi", Fraction(self.hi))
        if self.lo > self.hi:
            raise ValueError("interval endpoints are out of order")

    @property
    def width(self):
        return self.hi - self.lo

    @property
    def midpoint(self):
        return (self.lo + self.hi) / 2

    def __add__(self, other):
        if isinstance(other, Interval):
            return Interval(self.lo + other.lo, self.hi + other.hi)
        return Interval(self.lo + other, self.hi + other)

    __radd__ = __add__

    def __neg__(self):
        return Interval(-self.hi, -self.lo)

    def __sub__(self, other):
        return self + (-other)

    def __rsub__(self, other):
        return -self + other

    def __mul__(self, other):
        if not isinstance(other, Interval):
            a, b = self.lo * other, self.hi * other
            return Interval(min(a, b), max(a, b))
        corners = (self.lo * other.lo, self.lo * other.hi,
                   self.hi * other.lo, self.hi * other.hi)
        return Interval(min(corners), max(corners))

    __rmul__ = __mul__

    def reciprocal(self):
        if self.lo <= 0 <= self.hi:
            raise UncertainDenominator("denominator enclosure contains zero")
        return Interval(1 / self.hi, 1 / self.lo)

    def __truediv__(self, other):
        if isinstance(other, Interval):
            return self * other.reciprocal()
        return self * (Fraction(1) / other)

    def __rtruediv__(self, other):
        return other * self.reciprocal()

    def __pow__(self, exponent):
        if not isinstance(exponent, int):
            return NotImplemented
        if exponent < 0:
            return self.reciprocal() ** (-exponent)
        a, b = self.lo ** exponent, self.hi ** exponent
        if exponent > 0 and exponent % 2 == 0 and self.lo <= 0 <= self.hi:
            return Interval(0, max(a, b))
        return Interval(min(a, b), max(a, b))


def _endpoints(value):
    if isinstance(value, Interval):
        return (value.lo,) if value.lo == value.hi else (value.lo, value.hi)
    return (value,)


def multi_affine_ratio(numer, denom, t, u):
    """Range of (A+B*t+C*u+D*t*u)/(a+b*t+c*u+d*t*u).

    Numerator coefficients may have interval bounds independent of t and u,
    e.g. from the missing mass. Denominator coefficients are exact scalars.
    With positive corner denominators, the
    ratio at any point is a convex combination of its corner values, using
    the bilinear interpolation weights times the corner denominators.
    """
    all_inputs = (t, u, *numer, *denom)
    if not any(isinstance(v, Interval) for v in all_inputs) and not all(
            isinstance(v, Rational) for v in all_inputs):
        # Symbolic real variables, e.g. Z3 expressions used in an exact sign
        # decision. Positivity of the denominator is part of the model.
        top = numer[0] + numer[1]*t + (numer[2] + numer[3]*t)*u
        bottom = denom[0] + denom[1]*t + (denom[2] + denom[3]*t)*u
        return top / bottom
    values = []
    for x, y in product(_endpoints(t), _endpoints(u)):
        bottom = denom[0] + denom[1]*x + (denom[2] + denom[3]*x)*y
        if bottom <= 0:
            raise UncertainDenominator("positive denominator required at all corners")
        top = numer[0] + numer[1]*x + (numer[2] + numer[3]*x)*y
        values.append(top / bottom if isinstance(top, Interval) else Fraction(top, bottom))
    if isinstance(t, Interval) or isinstance(u, Interval) or any(isinstance(v, Interval) for v in values):
        corners = [_as_interval(v) for v in values]
        return Interval(min(v.lo for v in corners), max(v.hi for v in corners))
    return values[0]


def _as_interval(value):
    return value if isinstance(value, Interval) else Interval(value, value)


@dataclass(frozen=True, slots=True)
class Witness:
    cell: tuple
    t: Fraction
    u: Fraction
    epsilon: Fraction | None
    value: Fraction


@dataclass(frozen=True, slots=True)
class Extrema:
    minimum: Interval
    maximum: Interval
    min_witness: Witness
    max_witness: Witness
    converged: bool
    splits: int


def bound_extrema(model, *, epsilon=None, tolerance=Fraction(1, 1000),
                  max_splits=12000, cells=None):
    """Enclose the infimum and supremum, including limits at excluded endpoints.

    epsilon=None selects the first-order slope. A scalar fixes the missing
    mass, and (low, high) allows all masses in that closed interval.
    Both enclosures have absolute width at most tolerance when converged.
    A mass budget (0, high) with high > 0 also gives a positive-mass witness.
    Every reported witness uses strictly positive finite pendant length and
    lies strictly inside an edge if its attachment cell is an open edge.

    Boxes use (edge position t, compactified length u, optional mass). Each
    split bisects the longest remaining side relative to its initial width.
    Intervals enclosing zero in a positive denominator trigger subdivision.
    Previously proved bounds remain valid during subdivision. On the finite
    cell closures with positive true denominators, rational interval widths
    tend to zero under this bisection. Midpoint witnesses converge to the
    same image, including one-sided limits. A finite budget can stop early.
    """
    tolerance = Fraction(tolerance)
    if tolerance <= 0 or max_splits < 0:
        raise ValueError("tolerance must be positive and max_splits nonnegative")
    if isinstance(epsilon, (tuple, list)):
        low, high = map(Fraction, epsilon)
        mass = Interval(low, high)
    else:
        mass = None if epsilon is None else _as_interval(Fraction(epsilon))
    if mass is not None and not 0 <= mass.lo <= mass.hi < 1:
        raise ValueError("require 0 <= epsilon <= upper bound < 1")
    selected_cells = tuple(model.cells if cells is None else cells)
    if not selected_cells:
        raise ValueError("at least one attachment cell is required")

    # The all-tree Lipschitz bound gives a slope limit 96. Raw differences of
    # scores lie in [-1,1]. These enclosures also cover an undecided box.
    cap = Fraction(96) if mass is None else min(Fraction(1), 96 * mass.hi)
    outer = Interval(-cap, cap)
    boxes = {}
    min_heap, max_heap = [], []
    next_id = 0
    best_low = best_high = None

    def observe(cell, t, u, e):
        nonlocal best_low, best_high
        value = Fraction(model.value(cell, t, u, e))
        if best_low is None or value < best_low.value:
            best_low = Witness(cell, t, u, e, value)
        if best_high is None or value > best_high.value:
            best_high = Witness(cell, t, u, e, value)

    def add_box(cell, coords, previous):
        nonlocal next_id
        args = [v.lo if v.width == 0 else v for v in coords]
        e = None if len(args) == 2 else args[2]
        try:
            value = _as_interval(model.value(cell, args[0], args[1], e))
            enclosure = Interval(max(value.lo, previous.lo), min(value.hi, previous.hi))
        except UncertainDenominator:
            enclosure = previous
        center = [v.midpoint for v in coords]
        observe(cell, center[0], center[1], center[2] if len(center) == 3 else None)
        box_id = next_id
        next_id += 1
        boxes[box_id] = (cell, coords, enclosure)
        heappush(min_heap, (enclosure.lo, box_id))
        heappush(max_heap, (-enclosure.hi, box_id))

    unit = Interval(0, 1)
    half = Fraction(1, 2)
    # Interior witnesses very near omitted faces help for extrema at a limit.
    near = Fraction(1, 4096)
    for cell in selected_cells:
        is_edge = cell[0] == "edge"
        coords = (unit if is_edge else Interval(half, half), unit)
        if mass is not None:
            coords += (mass,)
        add_box(cell, coords, outer)
        trial_masses = (None,) if mass is None else _endpoints(mass)
        if mass is not None and mass.lo == 0 < mass.hi:
            trial_masses = (near * mass.hi, mass.hi)
        for t, u, e in product((near, 1-near) if is_edge else (half,),
                               (near, 1-near), trial_masses):
            observe(cell, t, u, e)

    def first_active(heap):
        while heap[0][1] not in boxes:
            heappop(heap)
        return heap[0]

    widths = (1, 1) if mass is None else (1, 1, mass.width)
    for splits in range(max_splits + 1):
        lo, low_id = first_active(min_heap)
        minus_hi, high_id = first_active(max_heap)
        lower = Interval(lo, best_low.value)
        upper = Interval(best_high.value, -minus_hi)
        done = max(lower.width, upper.width) <= tolerance
        if done or splits == max_splits:
            return Extrema(lower, upper, best_low, best_high, done, splits)
        box_id = low_id if lower.width >= upper.width else high_id
        cell, coords, enclosure = boxes.pop(box_id)
        d = max(range(len(coords)), key=lambda i: coords[i].width / widths[i] if widths[i] else 0)
        side = coords[d]
        for sub in (Interval(side.lo, side.midpoint), Interval(side.midpoint, side.hi)):
            add_box(cell, coords[:d] + (sub,) + coords[d+1:], enclosure)
