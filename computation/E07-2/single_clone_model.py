"""First-order and exact finite-mass effects of grafting one missing leaf."""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations

from single_clone_bounds import Interval, multi_affine_ratio


def _balance(a, b):
    return 4 * a * b / (a + b)**2


def _poly(coefficients, t, u):
    a, b, c, d = coefficients
    return a + b * t + (c + d * t) * u


@dataclass(frozen=True)
class OldPair:
    x: object
    y: object
    mass: Fraction
    kernel: Fraction
    balance: Fraction
    sides: tuple


@dataclass(frozen=True)
class Triangle:
    pair: OldPair
    receiving: tuple
    old_numerator: tuple
    x_numerator: tuple
    y_numerator: tuple
    denominator: tuple


class SingleCloneModel:
    """On an observed rooted metric tree, add mass e and scale the old masses by 1-e.

    tree supplies parent, path (root to node), distance (all node pairs), and
    height, as in verify_balance.Tree. Node labels may be arbitrary hashables.
    Cell ('edge', v) is the open edge ending at v, with t measured from its
    parent. Cell ('node', v) attaches directly to v and ignores t. u=L/(1+L)
    for pendant length L. At geometric endpoints value() takes the limit from
    the indicated cell; it does not contract positive-mass branching events.
    """

    def __init__(self, tree, q):
        self.tree = tree
        if any(weight < 0 or (weight and x not in tree.parent) for x, weight in q.items()):
            raise ValueError("weights must be nonnegative and supported on the tree")
        self.q = {x: Fraction(weight) for x, weight in q.items() if weight}
        if sum(self.q.values()) != 1:
            raise ValueError("the observed weights must sum to one")
        self.cells = tuple(("node", x) for x in tree.parent) + tuple(
            ("edge", x) for x, parent in tree.parent.items() if parent is not None
        )
        self.total = dict.fromkeys(tree.parent, Fraction(0))
        for x, weight in self.q.items():
            for v in tree.path[x]:
                self.total[v] += weight
        self.pairs = []
        self.W = (1 - sum(w**3 for w in self.q.values())) / 3
        for x, y in combinations(self.q, 2):
            sides = self._diverging_sides(x, y)
            balance = _balance(*(self.total[v] for v in sides)) if sides else Fraction(0)
            d = Fraction(tree.distance[x, y])
            kernel = sum(
                w * 2 * d / (d + tree.distance[z, x] + tree.distance[z, y])
                for z, w in self.q.items()
            )
            self.pairs.append(OldPair(x, y, self.q[x] * self.q[y], kernel, balance, sides))
        self.base = (
            sum(p.mass * p.kernel * p.balance for p in self.pairs) / self.W
            if self.W else Fraction(0)
        )
        self._cell_data = lru_cache(maxsize=None)(self._build_cell)

    def _diverging_sides(self, x, y):
        for a, b in zip(self.tree.path[x], self.tree.path[y]):
            if a != b:
                return a, b
        return ()

    def _new_split(self, x, kind, v):
        """Old masses on the x side and the graft side; None means ancestor pair."""
        sides = self._diverging_sides(x, v)
        if sides:
            return tuple(self.total[side] for side in sides)
        path = self.tree.path[x]
        if v not in path:
            return None
        if kind == "edge":
            return self.total[v], Fraction(0)
        if x == v:
            return None
        child = path[path.index(v) + 1]
        return self.total[child], Fraction(0)

    def _build_cell(self, cell):
        kind, v = cell
        tree = self.tree
        if v not in tree.parent or kind not in ("node", "edge"):
            raise ValueError("unknown attachment cell")
        if kind == "edge" and tree.parent[v] is None:
            raise ValueError("the root has no incoming edge")
        start = tree.parent[v] if kind == "edge" else v
        splits = {x: self._new_split(x, kind, v) for x in self.q}
        triangles = []
        for pair in self.pairs:
            x, y = pair.x, pair.y
            receiving = ()
            if pair.sides:
                a, b = pair.sides
                if a in tree.path[v]:
                    receiving = self.total[a], self.total[b]
                elif b in tree.path[v]:
                    receiving = self.total[b], self.total[a]
            # r_i(t) is affine on the open edge since all old samples are nodes.
            dx = Fraction(tree.distance[start, x])
            dy = Fraction(tree.distance[start, y])
            tx = tree.distance[v, x] - dx
            ty = tree.distance[v, y] - dy
            d = Fraction(tree.distance[x, y])
            perimeter = d + dx + dy
            triangles.append(Triangle(
                pair, receiving,
                (2 * d, 0, -2 * d, 0),
                (2 * dx, 2 * tx, 2 * (1 - dx), -2 * tx),
                (2 * dy, 2 * ty, 2 * (1 - dy), -2 * ty),
                (perimeter, tx + ty, 2 - perimeter, -tx - ty),
            ))
        return splits, tuple(triangles)

    def value(self, cell, t, u, eps=None):
        """Return the slope at zero, or the exact grafted score minus base for eps."""
        splits, triangles = self._cell_data(cell)
        if not self.W:
            # Two positive points either split or lie on one ancestor chain.
            fork = next(iter(splits.values())) is not None
            if eps is None:
                return Fraction(4 if fork else 0)
            return 4 * eps * (1 - eps) if fork else Fraction(0)

        e = Fraction(0) if eps is None else eps
        kept = 1 - e
        use_intervals = any(isinstance(coord, Interval) for coord in (t, u, e))
        new_scores = {}
        for x, sides in splits.items():
            if sides is None:
                new_scores[x] = Fraction(0)
            else:
                a, b = sides  # the graft adds mass on the b side
                total = a + b
                denominator = total + (1 - total) * e
                new_scores[x] = 4 * kept * a * (b + (1 - b) * e) / denominator**2

        # Triangles with a repeated old point contribute D_x(x,new)=1.
        cross = sum(self.q[x]**2 * value for x, value in new_scores.items())
        new_mean = sum(self.q[x] * value for x, value in new_scores.items())
        old_change = Fraction(0)
        for row in triangles:
            pair = row.pair
            balance = pair.balance
            if row.receiving:
                a, b = row.receiving  # old sides in receiving, unaffected order
                total = a + b
                denominator = total + (1 - total) * e
                new_share = (a + (1 - a) * e) / denominator
                # (beta_e-beta_0)/e, defined also at e=0.
                change = 4 * b / (total * denominator) * (1 - new_share - a / total)
                old_change += pair.mass * pair.kernel * change
                balance = balance + e * change
            numer = tuple(
                balance * f + new_scores[pair.x] * g + new_scores[pair.y] * h
                for f, g, h in zip(row.old_numerator, row.x_numerator, row.y_numerator)
            )
            if use_intervals:
                share = multi_affine_ratio(numer, row.denominator, t, u)
            else:
                share = _poly(numer, t, u) / _poly(row.denominator, t, u)
            cross += pair.mass * share

        # W_e=(1-e)[(1-e)^2 W+e]. Cancel 1-e and, for the slope, e.
        denominator = self.W + (1 - 2 * self.W) * e + self.W * e**2
        divided_difference = (
            kept**2 * old_change + kept * cross + e * new_mean - self.base
        ) / denominator
        return divided_difference if eps is None else e * divided_difference
