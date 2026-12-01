"""Generate the published comparison table from the exact certificate programs."""
from pathlib import Path
from subprocess import check_output
import sys

suite = Path(__file__).resolve().parent / "E07-2"


def lines(program):
    return check_output([sys.executable, "-B", str(suite / program)], text=True).splitlines()[1:]


def main():
    fixed = {}
    for line in lines("compare_retained_rankings.py"):
        loss, _, _, stable, *_ = line.split(" | ")
        fixed["2", loss] = int(stable)
    for line in lines("compare_topology_rankings.py"):
        n, loss, _, _, _, _, stable, _, _ = line.split()
        fixed[n, loss] = int(stable)
    multi = {}
    for line in lines("multiclone_outer.py"):
        n, loss, total, stable, flipped, unknown = line.split()
        assert int(unknown) == 0 and int(stable) + int(flipped) == int(total)
        multi[n, loss] = int(stable)
    print(r"\begin{tabular}{llrrr}\toprule")
    print(r"Missing mass & Hidden population & Two leaves & Four leaves & Five leaves \\ \midrule")
    for loss, label in [("1/100", r"1\%"), ("1/50", r"2\%")]:
        for method, data in [("one terminal tip", fixed), ("arbitrary finite size", multi)]:
            counts = [str(data[n, loss]) for n in ["2", "4", "5"]]
            print(" & ".join([label, method, *counts]) + r" \\")
    print(r"\bottomrule\end{tabular}")


if __name__ == "__main__":
    main()
