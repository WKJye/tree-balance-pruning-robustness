"""Plot the three-leaf path by evaluating both original scores on the same tree."""
from fractions import Fraction
from math import log
from pathlib import Path
import sys
import matplotlib
matplotlib.use("Agg")
import matplotlib.pyplot as plt

base = Path(__file__).resolve().parent
sys.path.insert(0, str(base / "E07-2"))
from verify_balance import Tree, pair_sums, ratio

tree = Tree({"o": None, "a": "o", "b": "o", "c": "o"},
            {"o": 0, "a": 1, "b": 1, "c": 1})
x, entropy, balance = [], [], []
for index in range(1, 301):
    e = Fraction(index, 900)
    weights = {"o": Fraction(0), "a": (1-e)/2, "b": (1-e)/2, "c": e}
    x.append(float(e))
    entropy.append(-sum(float(p)*log(float(p)) for p in weights.values() if p) / log(3))
    balance.append(float(ratio(pair_sums(tree, weights, "averaged"))))

fig, ax = plt.subplots(figsize=(5.5, 2.9))
ax.plot([0, *x], [log(2)/log(3), *entropy], color="#91512f", label="Entropy balance $J^1$", lw=1.8)
ax.plot([0, *x], [1, *balance], color="#206577", label="Branch balance $B_\\star$", lw=1.9)
ax.scatter(0, log(2)/log(3), s=27, facecolor="white", edgecolor="#91512f", zorder=5)
ax.scatter(0, 1, s=26, color="#206577", zorder=5)
ax.set(xlabel="Third leaf mass $e$", ylabel="Score", xlim=(-.012,.339), ylim=(.59,1.035))
ax.legend(loc="lower right", fontsize=8, frameon=False)
ax.spines[["top","right"]].set_visible(False)
fig.tight_layout()
out = base.parent / "manuscript" / "figures" / "star-pruning.pdf"
fig.savefig(out, metadata={"CreationDate": None, "ModDate": None})
