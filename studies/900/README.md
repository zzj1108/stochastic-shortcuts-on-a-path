# Study 900 · The third tip and eighteen matched indices

[研究入口](../../papers/900.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Result

Suppose a degree-57 Moore graph of diameter two has no Petersen copy. At one base fix the three batches of sizes 19, 19, 17 from [Study 898](../898/EN.md), available if the weighted area of [Study 887](../887/EN.md) reaches 87,538. All selected rectangles are kept fixed. Use the counts T, E, M of [Study 899](../899/EN.md).

* **Cost.** J = T + E ≥ 520, hence M + 4E ≥ 2,080. The two accounts price extra internal edges and crossings with no middle in common. On a pure third-batch endpoint the accounts together cost at least 32, except at the third tip where they cost at least 30.
* **Equality.** J = 520 forces the three centres and the three shared endpoints to form a hexagon. All three opposite-pair tips are selected. The large batches have 18 direct matches after trimming. Fifteen common grid middles together with the third centre and the two coordinate labels force the branch permutation to preserve these eighteen indices.
* **Reuse.** At equality a given outside branch supplies at most 48 of the 54 reverse positions on these indices, and at most 108 of 114 on the complement. This uses the spacing argument of [Study 883](../883/EN.md) on the two invariant parts separately. This counts three sides at one root. It is not a bound over all roots.
* **Near equality.** At J ≤ 521 the hexagon persists, with at least 17 direct matches between the large batches. If the third tip is selected, at least sixteen of its witnesses have both ends in the direct matching.
* **Conditional global sum.** Under the additional area inequality D ≥ 28 × 290,472,000 the sum of J over one triple per qualifying base is at least 83,200. Base labels are retained.

The bounds are necessary conditions. The study does not prove attainability, rule out the higher-cost cases, or prove that a Petersen subgraph must exist.

## Verification scope

[P900.lean](P900.lean) imports only Std. It adapts the graph and incidence lemmas of Study 899. [build.log](build.log) records the dependencies of all 53 theorems, including reused arguments.

| Part | Lean entry points | Inputs supplied by the written argument |
|---|---|---|
| Edge charging and columns | sameEdge, edgeBound, pay, spareRoute, outsideOnly, twoArms, price, prices | Oriented edge lists, allocation to the correct cells, path partitions and membership data |
| Cost and tips | side, missing, joint, noThird, minimum, universal, global, near | Matching incidences, counts after trimming, the applicable configuration and the prior adjacent-centre estimate |
| Eighteen indices | tipMatch, fullLabels, atTip, saturation, arcs, permutation, longCycles, differentReturn | Grid membership and the witness list assembled from the tip column, labels and centre |
| Branch capacity | spacing, noThree, permSum, windowSum, region, reuse | Cyclic branch records, shift permutations and period decomposition of the two parts |

The graph-to-record construction is written mathematics. No end-to-end formal proof from the bare Moore graph axioms is claimed. The dependencies allowed by the audit are propext, Classical.choice and Quot.sound.

[check.py](check.py) independently prices endpoint profiles and external middles, enumerates column and missing-intersection data, computes the minimum of the maximum of the two accounts by dynamic programming, checks label deficits and evaluates cyclic binary capacities for every period partition. [check.log](check.log) gives the output. The program optimizes relaxations, without constructing a degree-57 graph.

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Download the archive and digest into one folder.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay900
cd replay900
sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), rebuilds in a fresh directory and compares the two logs byte for byte. Mathlib and network access are unnecessary.

For page reproduction use `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if needed. [visual.log](visual.log) records 48 RGB digests at 144 dpi. Font versions can affect these digests.
