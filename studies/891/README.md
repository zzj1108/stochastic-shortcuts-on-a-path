# Study 891 · Weighted cores and deletion bounds for closed rectangles

[入口 · Overview](../../papers/891.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Statement

Assume a hypothetical degree-57 diameter-two Moore graph with no Petersen copy. Give the six rectangle types of [Study 887](../887/README.md) their based partner graph. The quantitative conclusions below assume weighted area D ≥ 28C. Here C = 290,472,000 counts based cells. The earlier minimum pentagon long count and R = 0 suffice by [Study 886](../886/EN.md) §§13–14 and [Study 887](../887/EN.md) §§19–20.

* At the degree-46 threshold, an induced subgraph has minimum degree at least ten and at least **155,662** vertices with at least 46 partners inside that subgraph. The same number is a lower bound on vertex deletions to obtain maximum degree at most 45. At least **3,312** vertex-disjoint stars with 46 leaves can be chosen. They can share grid cells. The high-degree vertices occur at 72 or more bases.
* The ordinary **19-core contains at least 2,012,021 vertices** across at least 915 bases. This is a separate core. Its edge count exceeds eighteen times its order by at least 63,669,116.
* The full graph contains at least 2,096,973,128 unordered partner pairs. Sections 20–23 give the other thresholds and the weaker inputs sufficient for existence.

Each numerical conclusion concerns based rectangles. The weighted-area condition is not established for all Petersen-free candidates. Neither a positive global Petersen count nor nonexistence of a Moore graph follows here.

## Proof map

[Lean source](P891.lean) · [Axiom report](build.log) · [Geometric and numerical checks](check.py) · [Check log](check.log)

The Lean file imports only Std. It has 39 named theorems. The statements separate deductions from their geometric and counting inputs.

1. Sections 2–5 use the matching model, edge uniqueness and cell multiplicity from Studies 886–890. The estimates apply to arbitrary induced subfamilies, with multiplicities and repetition flags recomputed after restriction.
2. Sections 6–10. Geometry.induced is the three-edge count given that omitted edges form a matching. Geometry.shortPaths uses the normalized common labels and diagonal adjacencies to derive a triangle or two distinct middle vertices. The text normalizes the cyclic orders. Geometry.extra keeps the extra charge separate from the reserved endpoints. Group records take the double-sender endpoint bound as input. The groups and axisBound theorems check their payments and the alternative reserves.
3. Sections 11–16. The three schemes and seven parameter rows are explicit. The pairTable and cellTable theorems check every allowed dimension, flip, overlap and multiplicity. Scheme C is the uniform edge-value scheme. Sum.master combines the pair, group and cell sums. Sum.Data supplies the identities from double counting, the bound on unpaired six-label groups and the slot budget including the reserved endpoints. The proof of those inputs from the actual graph uses §§4–14 of the manuscript. Sum.surplus gives the global excess over eighteen edges per vertex.
4. Sections 17–19. Prune.Steps records the exact vertex and edge price changes at each deletion. Prune.transfer proves the telescoping inequality. The support, localBound and manyBases theorems verify the floor on stable degrees, the bound per base and its sum. Stable.mono, survives, nested and afterRemoval treat nonnegative weights and the inclusion of a recomputed stable set after deletion. The finite stopping argument and the instantiation of deletion steps by actual partner lists are in the text.
5. Sections 20–23. Prune.resistance derives all seven deletion floors for the listed reduced families. Prune.starPacking, spread and robust check the numerical implications of maximal star selection, the base split and the long-period input. The combinatorial choices of stars and the global pentagon/claw inequality are external to Lean. Compilation does not construct a Moore graph or give an end-to-end Lean proof from its defining axioms.
6. Python reads the coefficient and threshold data from the Lean file, reconstructs minima by actual subsets, and independently checks the arithmetic with exact fractions. It enumerates all three edge-disjoint second cycles on a fixed six-set up to reversal. For the mixed obstruction it builds the simultaneous edges and detects short cycles using adjacency and common neighbours. The pair check expands four special oriented size records into two alternatives each. The cell check enumerates repetition flags instead of using the maximum in Lean. No optimizer output is trusted during replay.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay891
cd replay891
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
