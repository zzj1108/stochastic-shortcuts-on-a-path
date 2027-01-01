# Study 892 · Four stars at one base inside the 19-core

[入口 · Overview](../../papers/892.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Result and assumptions

Consider a hypothetical Petersen-free degree-57 diameter-two Moore graph. Partners are intersecting rectangles from [Study 887](../887/EN.md) at one base, with both axis supports different. All statements about disjoint vertices refer to distinct based rectangles. Their grid cells may overlap. Stars need not be induced.

A direct edge or a two-step route through an external middle vertex uses the same resource as any other short route between the same endpoints. In particular a 6 by 6 receiver allows at most one further doubly alternating 6 by 6 sender per alternating triple block. At most four such senders fit across all blocks. A 4 by 6 receiver already exhausts its class (2,2). These exclusions require no global weighted-area lower bound.

Under the additional hypothesis D ≥ 28C of §3, the following selections are forced. All stars in a row lie at the same base. The first star of the second row belongs to the 24-core, which is contained in the 19-core. The other stars belong to the 19-core. Every choice at a step extends to the next one within the row, using only the vertices left after earlier choices. Different rows may reuse vertices.

| Leaves in order | Distinct rectangles | Strict local threshold on Dₑ | Minimum bases |
| --- | ---: | ---: | ---: |
| 54, 49, 44, 39 | 190 | 87,637 | 101 |
| 47, 50, 44, 39 | 184 | 87,466 | 202 |
| 50, 50, 44, 39 | 187 | 87,682 | 75 |

At least 14,413,480 rectangles have at least 39 partners inside the 19-core. At least 699,834 have at least 47 partners inside the 24-core. These counts are across bases. [Study 891](../891/README.md) controlled a different high-degree subgraph and the size of the 19-core separately.

The area hypothesis follows, for example, at the pentagon minimum with R = 0 by [Study 886](../886/EN.md) §§13–14 and [Study 887](../887/EN.md) §§19–20. For one base supporting the first row, K ≤ 95,033,249 also suffices. No argument here forces the area hypothesis or this bound on K for every Petersen-free candidate. The four stars have not been excluded. The global positive Petersen lower bound remains open in this series.

## Proof map

[Lean source](P892.lean) · [Axiom report](build.log) · [Independent checks](check.py) · [Check log](check.log)

The Lean file imports only Std. It gives 44 theorem reports. Its input interfaces are explicit, so the proof can be audited separately from the geometric construction in the manuscript.

1. Sections 2–8. Geometry.Grid records the short-cycle exclusions and unique ownership of used edges. Geometry.uniqueRoute and injection prove uniqueness on consistently ordered endpoints. Geometry.capacity counts a supplied duplicate-free route list inside an endpoint pool. The block, receiver and saturation consequences take their route and pool sizes as hypotheses. The matching argument giving unique ownership, the construction of those lists, the sizes of the pools and the multiplicity bound are in the manuscript.
2. Sections 9–11. Geometry.matrix gives membership in axes from the first five margin equations and the supplied marginal rows. The margins come from the cycle subsets of §10. The map from directed steps to distance counts is justified in §11. Python regenerates the margins from subsets and verifies coverage by actual cycle alignments. It also enumerates every relaxed table by row compositions and builds the route pools directly.
3. Sections 12–18. For each of the six cuts, entry lists twelve rows in the order of §15. The price fields w,p,r,q,s,x,y,z,T follow §13. The first test in verify uses only the guaranteed internal edge counts, with path prices set to zero. Failing this test invokes the full distance tables. Sum.billMono and Sum.pair justify this shortcut for the records in Sum.Pair. Sum.funding handles either payment order. The cell tests use the integer factor 1,800. The two lists in Sum.Data distinguish the two possible payment directions, including when the same profile recurs. The record takes the meeting, capacity, payment and area counts from §§5–18. Sum.master and oneBase deduce the restricted area bound.
4. Sections 19–22. Stars.Restriction supplies each residual ledger, the area loss bound, the later-degree cap for fringe vertices and actual surviving neighbour lists of the original core. The manuscript constructs these by retaining a fixed peeling order. Stars.select extracts a star avoiding a prescribed list. The four, mixed and twins theorems build the three chains with explicit successive exclusion lists. Stars.split and across count bases above the thresholds.
5. Sections 22–24. The remaining numerical theorems check deletion, packing and spread bounds from the associated summed inequalities, plus the weaker input on K. The maximal-packing argument, identification of core predicates with actual cores, construction of all the records from a Moore graph and the earlier pentagon/claw inequality are outside Lean. This is a formal proof from those interfaces, with a written geometric derivation. It does not certify the entire implication starting from raw Moore graph axioms.
6. The Python program rechecks the full pair fees without using the shortcut. It checks 115,992 profiles per cut, 324 cell tests per cut, the strict local thresholds and the global floors. All arithmetic in replay is exact. The optimizer used to find the prices is unnecessary.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay892
cd replay892
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
