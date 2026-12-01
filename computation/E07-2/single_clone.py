"""Sharp one-leaf error bounds for B-star. All input numbers can be rational."""

import argparse
import json
from fractions import Fraction as F
from pathlib import Path

from single_clone_bounds import Witness, bound_extrema
from single_clone_model import SingleCloneModel
from verify_balance import Tree


def read_observation(path):
    data = json.loads(Path(path).read_text(encoding="utf-8"), parse_float=F)
    parent, length, mass = {}, {}, {}
    for node in data["nodes"]:
        name, up = node["id"], node["parent"]
        if not isinstance(name, str) or name in parent:
            raise ValueError("each node id must be a unique string")
        parent[name] = up
        mass[name] = F(node.get("q", 0))
        if up is not None:
            length[name] = F(node["length"])
    if list(parent.values()).count(None) != 1 or any(d <= 0 for d in length.values()):
        raise ValueError("expected one root and strictly positive edge lengths")
    if any(v < 0 for v in mass.values()) or sum(mass.values()) != 1 or sum(v > 0 for v in mass.values()) < 2:
        raise ValueError("q must be a probability distribution with at least two positive nodes")
    visited = set()
    for name in parent:
        chain = set()
        while name is not None and name not in visited:
            if name in chain or name not in parent:
                raise ValueError("cycle or unknown parent")
            chain.add(name)
            name = parent[name]
        visited.update(chain)
    cap = F(data["epsilon_max"]) if "epsilon_max" in data else None
    if cap is not None and not 0 <= cap < 1:
        raise ValueError("epsilon_max must be in [0,1)")
    return SingleCloneModel(Tree(parent, length), mass), cap


def witness_dict(w):
    return dict(cell=list(w.cell), edge_fraction=str(w.t) if w.cell[0] == "edge" else None,
                pendant_length=str(w.u / (1 - w.u)), epsilon=str(w.epsilon) if w.epsilon is not None else None,
                value=str(w.value))


def rank_by_bounds(high, low, first, second):
    """Is a strict reversal of high.base > low.base attainable?"""
    if high.base + first.minimum.lo >= low.base + second.maximum.hi:
        return {"strict_reversal": False, "method": "certified bounds"}
    if high.base + first.min_witness.value < low.base + second.max_witness.value:
        return {"strict_reversal": True, "method": "feasible witnesses",
                "high_tree_witness": witness_dict(first.min_witness),
                "low_tree_witness": witness_dict(second.max_witness)}
    return None


def exact_reversal(high, low, cap_high, cap_low, *, mass_mode="independent"):
    """Decide a strict sign by real polynomial feasibility for rational input."""
    import z3

    if mass_mode not in ("independent", "fixed", "shared"):
        raise ValueError("unknown missing-mass model")
    if mass_mode != "independent" and cap_high != cap_low:
        raise ValueError("the two trees must have the same missing abundance or cap")

    def estate(model, cell, cap, prefix):
        t, u, e = z3.Reals(" ".join(prefix + v for v in ("t", "u", "e")))
        conditions = [u > 0, u < 1, e <= cap, e > 0 if cap else e == 0]
        if mass_mode == "fixed":
            conditions.append(e == cap)
        if cell[0] == "edge":
            conditions.extend((t > 0, t < 1))
        else:
            conditions.append(t == F(1, 2))
        delta = model.value(cell, t, u, e) if cap else F(0)
        return (t, u, e), conditions, model.base + delta

    def witness(model, cell, cap, coords, assignment, precision):
        values = []
        for variable in coords:
            value = assignment.eval(variable, model_completion=True)
            if z3.is_algebraic_value(value):
                value = value.approx(precision)
            values.append(F(value.numerator_as_long(), value.denominator_as_long()))
        t, u, e = values
        if not (0 < t < 1 and 0 < u < 1 and (0 < e <= cap if cap else e == 0)):
            return None
        return Witness(cell, t, u, e, model.value(cell, t, u, e))

    left = [(cell, *estate(high, cell, cap_high, "a")) for cell in high.cells]
    right = [(cell, *estate(low, cell, cap_low, "b")) for cell in low.cells]

    # A separating score can prove infeasibility by checking three continuous
    # variables at a time, before testing pairs of attachment cells.
    cut = (high.base + low.base) / 2

    def excludes(entries, below):
        for _, _, conditions, score in entries:
            solver = z3.SolverFor("QF_NRA")
            solver.add(*conditions, score < cut if below else score > cut)
            if solver.check() != z3.unsat:
                return False
        return True

    if excludes(left, True) and excludes(right, False):
        return {"strict_reversal": False, "method": "certified separating score", "cut": str(cut)}
    for c1, coords1, cond1, b1 in left:
        for c2, coords2, cond2, b2 in right:
            solver = z3.SolverFor("QF_NRA")
            solver.add(*cond1, *cond2, b1 < b2)
            if mass_mode == "shared":
                solver.add(coords1[2] == coords2[2])
            status = solver.check()
            if status == z3.unsat:
                continue
            if status != z3.sat:
                raise RuntimeError(f"sign undecided by Z3: {solver.reason_unknown()}")
            assignment = solver.model()
            precision = 8
            while True:
                w1 = witness(high, c1, cap_high, coords1, assignment, precision)
                w2 = witness(low, c2, cap_low, coords2, assignment, precision)
                if w1 and w2 and high.base + w1.value < low.base + w2.value:
                    return {"strict_reversal": True, "method": "polynomial feasibility",
                            "high_tree_witness": witness_dict(w1), "low_tree_witness": witness_dict(w2)}
                precision *= 2
    return {"strict_reversal": False, "method": "polynomial infeasibility in every cell pair"}


def print_json(data):
    print(json.dumps(data, ensure_ascii=False, indent=2))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    for command in ("slope", "range", "compare"):
        sub = commands.add_parser(command)
        sub.add_argument("tree", help="JSON observation")
        sub.add_argument("--tolerance", type=F, default=F(1, 1000))
        sub.add_argument("--max-splits", type=int, default=12000)
        if command == "range":
            sub.add_argument("--epsilon", type=F, help="fix the missing abundance; default uses epsilon_max")
        if command == "compare":
            sub.add_argument("other", help="JSON observation with a lower observed score")
            sub.add_argument("--exact", action="store_true", help="use optional z3-solver if bounds overlap")
    args = parser.parse_args()
    model, cap = read_observation(args.tree)
    options = dict(tolerance=args.tolerance, max_splits=args.max_splits)
    if args.command == "slope":
        mass = None
    elif args.command == "range" and args.epsilon is not None:
        mass = args.epsilon
    elif cap is None:
        parser.error("this command needs epsilon_max in the JSON file")
    else:
        mass = (0, cap)

    result = bound_extrema(model, epsilon=mass, **options)
    if args.command == "compare":
        other, cap2 = read_observation(args.other)
        if other.base >= model.base or cap2 is None:
            parser.error("the first tree must score higher and both trees need epsilon_max")
        second = bound_extrema(other, epsilon=(0, cap2), **options)
        decision = rank_by_bounds(model, other, result, second)
        if decision is None and args.exact:
            try:
                decision = exact_reversal(model, other, cap, cap2)
            except ImportError:
                parser.error("the --exact fallback requires the Python package z3-solver")
        decision = decision or {"strict_reversal": None, "method": "refine the bounds or use --exact"}
        decision["high_score_bounds"] = [str(model.base + result.minimum.lo), str(model.base + result.maximum.hi)]
        decision["low_score_bounds"] = [str(other.base + second.minimum.lo), str(other.base + second.maximum.hi)]
        print_json(decision)
    else:
        print_json(dict(observed_score=str(model.base), converged=result.converged, splits=result.splits,
                        infimum_enclosure=[str(result.minimum.lo), str(result.minimum.hi)],
                        supremum_enclosure=[str(result.maximum.lo), str(result.maximum.hi)],
                        minimum_witness=witness_dict(result.min_witness), maximum_witness=witness_dict(result.max_witness)))


if __name__ == "__main__":
    main()
