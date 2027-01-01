# Study 894 · Ten partner matches and nineteen endpoints

[入口 · Overview](../../papers/894.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Result and assumptions

In a hypothetical Petersen-free Moore graph of degree 57 and diameter two, consider the six types of based rectangles from [Study 887](../887/EN.md). Keep their original ordinary 19-core labels after any deletions as in [Study 892](../892/EN.md). All records here require partnership. The middle must be outside its receiver. The sender supplies a synchronous edge from the middle to a cell of that receiver.

At a base of retained weighted area at least 87,293 there is a middle with more than 18 units of record weight (§9). Such a middle has a matching between ten distinct senders and ten distinct receivers. At least 19 different endpoints occur among **all** eligible records there, forcing at least 162 mixed pairs. A single ten-edge matching uses just ten of the endpoints.

For the graph matching endpoints to receivers let s be its matching number. Let A₄ count receivers with at least four recorded endpoints and T₀ count mixed pairs within receivers with multiplicity by receiver. At the same middle

- s + A₄ ≥ 19.
- 12s + T₀ ≥ 220.

Under the additional condition D ≥ 28C at least 304 bases qualify. At least 101 bases permit the ten partner matches together with four further disjoint stars of 41, 42, 44 and 39 leaves. At least 937,251 based middles qualify in total. At least 1,019,728,704 distinct based mixed pairs occur when all middles are included. This uses a larger endpoint set than [Study 893](../893/EN.md). Repeated pairs in T₀ are not added to this bound.

If no middle qualifies anywhere, the earlier inequality instead requires 16R + 54Δ ≥ 286,767,000 + E, where Δ = L − 871,416,000. This implication does not assume D ≥ 28C. See [Study 886](../886/EN.md) §13 and Study 887 §§19–20 for this input. The dispersed case s ≥ 19 remains possible in the estimates. Four endpoints in one receiver could belong to just two senders. The argument does not rule out four stars together or prove a positive global Petersen count.

## Proof map

[Lean source](P894.lean) · [Axiom report](build.log) · [Independent checker](check.py) · [Check log](check.log)

The formal file imports Std and reports on 62 theorems. It verifies the implications from the record and incidence interfaces. The reduction from a Moore graph to these interfaces is mathematical prose in the papers. In particular there is no end-to-end Lean theorem starting from an arbitrary degree-57 Moore graph.

1. Geometry.mixed derives the short-path exclusion from triangle and square exclusion and uniqueness of owners. Geometry.threeFree treats the final local obstruction for 66. The grid, multiplicities, actual axes, incidence labels and assignments to physical axes come from §§2–8.
2. Flow.Inc uses two bits for assigned nonpartners and a count of internal partner steps. Flow.slotBound proves the refund inequality from occupied slots. Flow.Ends provides the list, counts of repeated incidences in matched pairs at triples, the small-table formula and the gross-minus-loss bound of §9. Flow.marks tests the corrected quotas for all admitted cases in units of 26,771,144,400 per weight unit. Flow.parity, netBound and lower sum the bounds. The correction uses a common tie rule on the physical axes even when local coordinates are transposed.
3. The only price schedule is indexed by Cut 0. Geometry.matrix checks the contingency-table parameterization. Sum.Pair supplies the profiles and axis step minima from the geometry. Sum.rawPair uses minimum step counts where sufficient and the remaining distance tables otherwise. Sum.cost discards all core-core bills since the corresponding demand is zero. Sum.Data.space includes the separately computed refunds alongside only the other meetings. The manuscript proves the slot and path capacities and the incidence identities required by Sum.Data. Sum.master combines these with the cell tests and the supplied peeling bound.
4. Flow.Site takes a simple list of endpoint-receiver records with owners, the distinct endpoint support, per-record, per-edge and per-owner load bounds, maximum receiver degree and the bound on distinct senders. The file proves the receiver load bound. Bip.dual proves matching and cover duality. Flow.atMiddle treats both the owner matching and the endpoint support. Flow.congestion removes duplicate cover receivers. Flow.splitUpgrade gives a matching and a list of distinct receiver labels satisfying the two inequalities using the fee 4 max(0,d−3). Passing to an optimum matching and all receivers only increases the left sides. Flow.feePaid and actual check the pair floors given disjoint same-owner pairs. The two-directions rule and counting distinct pairs across middles are interpreted in §§5–6 and 18.
5. Flow.Ledger supplies reindexing of weights and refunds. Flow.main, dense, spread and afterCenters give the aggregate implications. Flow.alternative and noDenseBase use the earlier pentagon inequality. Stars.avoid takes the explicit star selection thresholds of Study 892 as input. Construction of the core and the earlier results are not reproved in this file.
6. The independent exact checker reconstructs all cycle margins, covers actual relative cycle alignments, builds the three pair pools and tests 115,992 coloured meetings, including 104 that need the path prices. It derives the 162 integer quotas again, checks 13,608 cell tests, enumerates the triple-cell assignments, verifies the cover bounds and checks matching versus cover on all 4,096 three-by-four bipartite graphs. Optimization software is unnecessary for replay.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay894
cd replay894
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
