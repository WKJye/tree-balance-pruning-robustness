"""Count certified B-star rankings for a cohort with the same missing abundance."""

import argparse
from fractions import Fraction as F
from itertools import combinations

from single_clone import exact_reversal, print_json, read_observation, witness_dict
from single_clone_bounds import Witness, bound_extrema


def old_certifies(high, low, epsilon, *, use_observed_weights):
    def radius(model):
        r = min(F(1), 96 * epsilon)
        if use_observed_weights:
            r = min(r, 25 * epsilon / (2 * model.W))
        return r

    return max(0, high.base - radius(high)) >= min(1, low.base + radius(low))


def paired_witness(high, low, first, second):
    # The interval optimizer can return distinct masses in the shared-cap case.
    # Evaluate both grafts at the same mass before accepting a reversal.
    left, right = first.min_witness, second.max_witness
    for e in dict.fromkeys((left.epsilon, right.epsilon)):
        a = high.value(left.cell, left.t, left.u, e)
        b = low.value(right.cell, right.t, right.u, e)
        if high.base + a < low.base + b:
            return {
                "high_witness": witness_dict(Witness(left.cell, left.t, left.u, e, a)),
                "low_witness": witness_dict(Witness(right.cell, right.t, right.u, e, b)),
            }
    return None


def cohort_counts(observations, epsilon, *, shared_cap=False, tolerance=F(1, 1000),
                  max_splits=2000, exact=False, show_pairs=False):
    if not 0 <= epsilon < 1 or len(observations) < 2:
        raise ValueError("need at least two trees and a missing abundance in [0,1)")
    limits = {}
    def bounds(name, model):
        if name not in limits:
            mass = (0, epsilon) if shared_cap else epsilon
            limits[name] = bound_extrema(model, epsilon=mass, tolerance=tolerance, max_splits=max_splits)
        return limits[name]

    counts = dict(observed_ties=0, ordered_pairs=0, global_96=0, stronger_old=0,
                  sharp_certified=0, strict_reversals=0, undecided=0)
    rows = []
    ordered = sorted(observations.items(), key=lambda item: item[1].base, reverse=True)
    for (h, high), (l, low) in combinations(ordered, 2):
        if high.base == low.base:
            counts["observed_ties"] += 1
            continue
        counts["ordered_pairs"] += 1
        pure = old_certifies(high, low, epsilon, use_observed_weights=False)
        old = old_certifies(high, low, epsilon, use_observed_weights=True)
        counts["global_96"] += pure
        counts["stronger_old"] += old
        extra = {}
        if old:
            outcome = "sharp_certified"
        else:
            left, right = bounds(h, high), bounds(l, low)
            if high.base + left.minimum.lo >= low.base + right.maximum.hi:
                outcome = "sharp_certified"
            else:
                witness = paired_witness(high, low, left, right)
                if witness:
                    outcome, extra = "strict_reversals", witness
                elif exact:
                    decision = exact_reversal(high, low, epsilon, epsilon,
                                              mass_mode="shared" if shared_cap else "fixed")
                    outcome = "strict_reversals" if decision["strict_reversal"] else "sharp_certified"
                    extra = decision
                else:
                    outcome = "undecided"
        counts[outcome] += 1
        if show_pairs:
            rows.append(dict(high=h, low=l, global_96=pure, stronger_old=old, outcome=outcome, **extra))
    gain = counts["sharp_certified"] - counts["stronger_old"]
    result = dict(epsilon=str(epsilon), mass_mode="shared_cap" if shared_cap else "fixed",
                  **counts, extra_over_stronger_old=[gain, gain + counts["undecided"]])
    if show_pairs:
        result["pairs"] = rows
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("trees", nargs="+", help="observation JSON files in the single_clone format")
    group = parser.add_mutually_exclusive_group(required=True)
    group.add_argument("--epsilon", type=F, help="same known loss in every tree")
    group.add_argument("--shared-cap", type=F, help="one common unknown loss up to this cap")
    parser.add_argument("--exact", action="store_true", help="use optional z3-solver for undecided pairs")
    parser.add_argument("--pairs", action="store_true", help="include decisions and available witnesses by pair")
    parser.add_argument("--tolerance", type=F, default=F(1, 1000))
    parser.add_argument("--max-splits", type=int, default=2000)
    args = parser.parse_args()
    if len(args.trees) < 2 or len(set(args.trees)) != len(args.trees):
        parser.error("supply two or more distinct file paths")
    epsilon = args.epsilon if args.shared_cap is None else args.shared_cap
    if not 0 <= epsilon < 1 or args.tolerance <= 0 or args.max_splits < 0:
        parser.error("require 0 <= missing abundance < 1, positive tolerance and nonnegative split budget")
    observations = {path: read_observation(path)[0] for path in args.trees}
    try:
        print_json(cohort_counts(observations, epsilon, shared_cap=args.shared_cap is not None,
                                 tolerance=args.tolerance, max_splits=args.max_splits,
                                 exact=args.exact, show_pairs=args.pairs))
    except ModuleNotFoundError as exc:
        if exc.name != "z3":
            raise
        parser.error("the --exact fallback for undecided pairs requires z3-solver")


if __name__ == "__main__":
    main()
