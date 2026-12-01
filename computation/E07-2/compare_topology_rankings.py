"""Count certified rankings on all four- or five-leaf rooted shapes, including polytomies."""

from argparse import ArgumentParser
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement
from math import comb

from single_clone_bounds import bound_extrema
from single_clone_model import SingleCloneModel
from verify_patterns import ultrametric


def shape_models(n):
    # An unordered rooted shape is a multiset of at least two smaller shapes.
    # Empty tuple means a leaf. Each list item stores leaf count as well.
    catalog = [(1, ())]
    for size in range(2, n + 1):
        shapes = []
        for degree in range(2, size + 1):
            eligible = [item for item in catalog if item[0] <= size - degree + 1]
            for children in combinations_with_replacement(eligible, degree):
                if sum(count for count, _ in children) == size:
                    shapes.append((size, tuple(shape for _, shape in children)))
        catalog.extend(shapes)

    def label(shape, labels):
        return tuple(label(child, labels) for child in shape) if shape else next(labels)

    weights = {str(i): F(1, n) for i in range(n)}
    models = []
    for _, shape in shapes:
        tree = ultrametric(label(shape, iter(weights)), leaf_depth=n - 1)
        models.append(SingleCloneModel(tree, weights))
    assert len(models) == {4: 5, 5: 12}[n]
    return models


def old_radius(model, e):
    return min(F(1), 96 * e, 25 * e / (2 * model.W))


def parenthesized(tree, node):
    children = tree.children[node]
    if not children:
        return str(node)
    return "(" + ",".join(parenthesized(tree, child) for child in children) + ")"


def classify_fixed(models, e, pairs, details):
    outcomes = {}
    pending = pairs
    for budget in (0, 16, 128, 1024):
        if not pending:
            break
        affected = {i for pair in pending for i in pair}
        boxes = {i: bound_extrema(models[i], epsilon=e, tolerance=F(1, 10**8),
                                  max_splits=budget) for i in affected}
        unresolved = []
        for h, l in pending:
            gap = models[h].base - models[l].base
            sufficient = gap + boxes[h].minimum.lo - boxes[l].maximum.hi
            witness = gap + boxes[h].min_witness.value - boxes[l].max_witness.value
            if sufficient > 0:
                outcomes[h, l] = "ordered"
                if details:
                    print(f"ordered {h}>{l}; certified gap >= {sufficient}")
            elif witness < 0:
                outcomes[h, l] = "reversible"
                if details:
                    print(f"reversible {h}>{l}; gap = {witness};",
                          boxes[h].min_witness, boxes[l].max_witness)
            else:
                unresolved.append((h, l))
        pending = unresolved
    if pending:
        raise ArithmeticError(f"could not certify {len(pending)} pairs: {pending}")
    return sum(result == "ordered" for result in outcomes.values())


def classify_cap(models, cap, pairs, details):
    # Both trees must use the same unknown e. Prove positivity on every
    # common mass band, or exhibit a strictly negative gap at the same e.
    reversed_pairs = set()
    margins = {}
    stack = [(F(0), cap, pairs, 0)]
    while stack:
        lower, upper, candidates, depth = stack.pop()
        pending = [pair for pair in candidates if pair not in reversed_pairs]
        if not pending:
            continue
        affected = {idx for pair in pending for idx in pair}
        budget = 0 if depth < 7 else 16 if depth < 10 else 128
        bounds = {i: bound_extrema(models[i], epsilon=(lower, upper),
                                   max_splits=budget) for i in affected}
        at_upper = {i: bound_extrema(models[i], epsilon=upper, max_splits=budget)
                    for i in affected}
        undecided = []
        for h, l in pending:
            gap = models[h].base - models[l].base
            safe = gap + bounds[h].minimum.lo - bounds[l].maximum.hi
            if safe > 0:
                margins[h, l] = min(margins.get((h, l), safe), safe)
                continue
            high = at_upper[h].min_witness
            low = at_upper[l].max_witness
            if gap + high.value - low.value < 0:
                reversed_pairs.add((h, l))
                if details:
                    print(f"reversible {h}>{l} at common e={upper};", high, low)
            else:
                undecided.append((h, l))
        if undecided:
            if depth == 16:
                raise ArithmeticError(f"uncertified mass band {lower}..{upper}: {undecided}")
            mid = (lower + upper) / 2
            stack.extend([(lower, mid, undecided, depth + 1),
                          (mid, upper, undecided, depth + 1)])
    if details:
        for pair in pairs:
            if pair not in reversed_pairs:
                print(f"ordered {pair[0]}>{pair[1]}; common-cap gap >= {margins[pair]}")
    return len(pairs) - len(reversed_pairs)


def classify(models, e, details=False, common_cap=False):
    pairs = [(i, j) if left.base > right.base else (j, i)
             for (i, left), (j, right) in combinations(enumerate(models), 2)
             if left.base != right.base]
    tied = comb(len(models), 2) - len(pairs)
    global_only = old = 0
    for h, l in pairs:
        gap = models[h].base - models[l].base
        global_only += gap >= 2 * min(1, 96 * e)
        old += gap >= old_radius(models[h], e) + old_radius(models[l], e)
    classify_tree_pairs = classify_cap if common_cap else classify_fixed
    preserved = classify_tree_pairs(models, e, pairs, details)
    assert global_only <= old <= preserved <= len(pairs)
    return tied, len(pairs), global_only, old, preserved, preserved - old, len(pairs) - preserved


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--leaves", type=int, nargs="+", choices=(4, 5), default=(4, 5))
    parser.add_argument("--eps", type=F, nargs="+",
                        default=list(map(F, ("1/1000", "1/200", "1/100", "1/50"))))
    parser.add_argument("--details", action="store_true", help="print rational pair certificates")
    parser.add_argument("--common-cap", action="store_true",
                        help="both trees share an unknown mass between zero and --eps")
    args = parser.parse_args()
    if any(not 0 < e < 1 for e in args.eps):
        parser.error("require 0 < epsilon < 1")
    print("leaves epsilon tied eligible global96 old_best sharp extra reversible")
    for n in args.leaves:
        models = shape_models(n)
        if args.details:
            for i, model in enumerate(models):
                print(f"tree {i}: {parenthesized(model.tree, model.tree.root)}; B*={model.base}")
        for eps in args.eps:
            print(n, eps, *classify(models, eps, args.details, args.common_cap), flush=True)
