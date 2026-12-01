# Research sources and validation

The mathematical source is WKJye/broom-tree-proofs at commit **d351da7e89af23a164b573d0624170869d1a4b00**. The report consolidates E07, E07-1 and E07-2 from this revision. The [claim map](theorem_mapping.md) names the original written arguments and corresponding formal declarations. The repository contains the scoped source components required to read the paper and reproduce its evidence.

## Editorial changes

The English paper first defines the observation operation, then the index and its domain. Section 2 distinguishes a fixed degree list, deletion of empty vertices, unary suppression with unit edge lengths, and absorption of a child subtree into its parent. Section 3 uses positive edge lengths and the arithmetic section expansion of the cited Noble–Verity model. Section 4 gives both the raw distance score and its reference-averaged form, with the abundance and split assumptions needed at the boundary. Sections 5 and 6 use restored minus observed as the error convention. The common-mass threshold for one hidden terminal vertex and fixed-mass comparisons for an arbitrary finite hidden population have distinct scopes. Section 7 gathers sampling results and gives the conditions for inference from synthetic marker counts. No human subject data enter the examples.

The E07, E07-1 and E07-2 Python and JSON files in [computation](../computation/) retain their committed contents. The single E01 module is an imported entropy/summation dependency. Two release-specific generators, [plot_pruning.py](../computation/plot_pruning.py) and [ranking_table.py](../computation/ranking_table.py), recalculate the figure and table from score definitions and certificate programs. The [formal source digest inventory](../formalization/sources.tsv) identifies each committed Lean module. Lake pins the transitive external dependencies. The theorem map distinguishes auxiliary formalizations and complete statements.

## Checks for Version 0.1

- Python 3.14.2 ran the 15 default computation and certificate suites, an additional common-cap ranking run, and independent regeneration of the LaTeX ranking table. The default programs include exact rational calculations, synthetic examples and numerical checks, each identified in the map. [Console output](computation.txt) · [Check script](check-computation.sh)
- Matplotlib 3.11.2 generated the pruning plot by evaluating the two indices on a three-leaf tree. Tectonic 0.17.0 compiled the 14-page PDF. All pages were rendered for visual inspection. The final LaTeX log contained no unresolved references or overfull boxes.
- Lean 4.19.0 built 13 mathematical modules. The dependency audit checked 317 theorem declarations against the allowed foundational axioms. Mathematical completeness and statistical identifiability are assessed per statement in the theorem map. [Build and axiom audit](formal-audit.md)
- The general stopping theorem supplies a theoretical finite optimization at prescribed accuracy. The included arbitrary-hidden-population benchmark program instead uses rigorous outer bounds and feasible finite trees. The synthetic benchmark's completeness does not establish that the practical procedure always returns a decisive answer on all inputs.

## Authorship and review

KJye Wang is the named author. AI systems contributed to proof exploration, formalization, software development, manuscript preparation, source comparison and release verification. The report does not document completed independent human mathematical review. Before journal submission, a specialist should review the scope of the signed deletion models, the constructive multiscale approximation proof, the formal/informal theorem boundaries and the novelty attribution. [Literature check](literature.md)

## Public archive

GitHub first published this repository on 2026-12-01T18:16:12Z (UTC). The archived edition uses [commit e7c3e678d48a79a07fa23015eda3436f6362ab4a](https://github.com/WKJye/tree-balance-pruning-robustness/commit/e7c3e678d48a79a07fa23015eda3436f6362ab4a). Zenodo published the record on 2026-12-01T18:35:40.963301+00:00 (UTC). The edition date 2026-12-02 uses the Asia/Tokyo calendar date of first GitHub availability. [Version DOI](https://doi.org/10.5281/zenodo.24727272) · [Concept DOI](https://doi.org/10.5281/zenodo.24727271)

| Public deposit file | SHA-256 | Bytes |
|---|---|---:|
| P07-v0.1.pdf | `e58317b90cd2800e315e60f27de7ab7801ad256600e18e4092c05dc9b6780939` | 168268 |
| RIGHTS.txt | `798ed7cfd8576f20510fadff516cd12c25ce601941b2878444ffd859adcca523` | 2321 |
| SHA256SUMS.txt | `4f10fcd52634f1b90d393b7d19090dc7ff985025d44b92b19b0ec527fb67de17` | 263 |
| tree-balance-pruning-robustness-v0.1.zip | `03a5cdd666068ef5bf4f919cab950f1fc474175bcb10d4a8f8220b1b448f70bc` | 326973 |

## Related research records

[Propagation of pruning bounds through statistical inference](https://github.com/WKJye/tree-balance-inference/commit/b463d6ceb12cdacedc2a36a82e626b29f5e22144)
