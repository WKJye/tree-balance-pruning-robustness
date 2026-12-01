# Pruning Limits and Robust Branch Balance on Weighted Rooted Trees

[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.24727272.svg)](https://doi.org/10.5281/zenodo.24727272)

**KJye Wang · Technical Report — Version 0.1 · December 2026**

[Read the paper (PDF)](manuscript/manuscript.pdf) · [LaTeX source](manuscript/main.tex) · [Theorem and evidence map](verification/theorem_mapping.md)

## Abstract

Removing arbitrarily little mass from a rooted tree may change an entropy-based balance index by almost its full range. We compute the jump under deletion and unary suppression, its sharp height-and-degree bound, and the minimax error from a sampled induced topology. For a branch-length generalization, distance-preserving compression permits jumps of either sign approaching unit magnitude. We introduce a pairwise branch balance score whose distance kernel averages over an independently sampled reference vertex. Its denominator depends only on the abundance distribution. The score is invariant under unary suppression, continuous under pruning even with unbounded rare branches, and globally Lipschitz in abundance. We derive sharp one-tip error envelopes, a finite-accuracy characterization for arbitrarily many missing vertices, and certified ranking comparisons. Sampling and impossibility results distinguish the balance of surviving branches from reconstruction of the original topology.

## Results

Sections 2 and 3 give a sharp fixed-skeleton entropy continuity bound, formulas for pruning and absorption of a child into its parent, the largest deletion jumps at bounded height and degree, and a finite-sample minimax obstruction. A branch-length model permits jumps approaching either end of the signed range.

Section 4 defines the reference-averaged score $B_\star$. It treats two sampled lineages as a pair and weights their branch balance by their normalized distance from a third sampled reference. The score is invariant under path compression, has a globally uniform abundance perturbation bound and has the correct pruning limit even for unbounded rare branch lengths.

Sections 5 and 6 give directional and finite-mass uncertainty ranges for one undetected terminal vertex, an arbitrary-precision characterization for any finite hidden population, and comparison certificates. For example, at 2% missing mass, 46 of the 66 strictly ordered five-leaf comparisons survive every single-tip restoration. Exactly 43 survive every finite restoration. Section 7 separates these deterministic results from guarantees for sampled branching patterns, cell labels and marker read counts.

## Files

| Directory | Contents |
| --- | --- |
| [manuscript](manuscript/) | Paper, figure, computed table and their LaTeX sources |
| [computation](computation/) | Reference algorithms, rational certificates, and synthetic checks for perturbations, missing vertices and rankings |
| [formalization](formalization/) | Scoped Lean 4 project, lock file, build driver and source digests |
| [verification](verification/) | Claim-to-source map, literature and provenance records, computation and formal audit results |

## Reproduction

From the repository root, use Python 3.10 or later for the certificate programs. Their default suite uses the standard library. It checks the finite benchmarks, the exact shared-mass threshold, explicit positive-length reversing trees, and regenerates and compares the published table.

```sh
sh verification/check-computation.sh
python3 -B computation/ranking_table.py > manuscript/sections/ranking-table.tex
```

Install Matplotlib to regenerate the figure. Tectonic with the AMS and standard LaTeX bundles compiles the paper.

```sh
python3 -B computation/plot_pruning.py
(cd manuscript && tectonic main.tex && cp main.pdf manuscript.pdf)
```

Install elan and the toolchain in `formalization/lean-toolchain` to build the 13 mathematical modules and run the axiom audit. A clean installation needs access to the dependencies in the Lake lock file.

```sh
(cd formalization && sh verify.sh)
```

The claim map distinguishes full tree statements, auxiliary lemmas and written-only results. The reference multivertex program uses finite outer certificates and explicit feasible witnesses. Its benchmark counts can be reproduced without implementing the general quantifier-elimination algorithm from Section 6. [Verification output](verification/computation.txt) · [Lean audit](verification/formal-audit.md)

## Citation and research status

Cite KJye Wang, *Pruning Limits and Robust Branch Balance on Weighted Rooted Trees*, Technical Report, Version 0.1 (2026). Machine-readable citation metadata are in [CITATION.cff](CITATION.cff).

All numerical examples use constructed trees. AI systems assisted proof exploration, formalization, software development, manuscript drafting and release checking. Independent specialist review has not been documented for this version. [Provenance](verification/provenance.md) · [Literature and attribution](verification/literature.md)

## Archive and rights

The GitHub release identifies the fixed source revision and its PDF. Zenodo preserves this edition and its supporting materials. The citation below identifies the archived version. The paper and research documentation use CC BY 4.0 and original software uses MIT. Third-party material retains its original terms. [Full rights notice](LICENSE) · [Citation metadata](CITATION.cff)

Wang, KJye (2026). *Pruning Limits and Robust Branch Balance on Weighted Rooted Trees* (Version 0.1). Zenodo. [Version DOI](https://doi.org/10.5281/zenodo.24727272) · [All versions](https://doi.org/10.5281/zenodo.24727271) · [Archived files](https://zenodo.org/records/24727272)
