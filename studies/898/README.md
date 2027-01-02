# Study 898 · Crossing paths in three disjoint matchings

[研究入口](../../papers/898.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Result and input

Suppose a degree-57 Moore graph of diameter two has no Petersen subgraph. Take the six types of [Study 887](../887/EN.md) at one base edge. Their weights are 45, 40, 48, 50, 60 and 72. The sum is Dₑ. Intersecting rectangles with both axis supports different are partners. Work in the 19-core of the partner graph.

At a middle z, a batch matches different grid neighbours p to different receivers containing p but avoiding z. The rectangle owning zp is the sender and must be a core partner of the receiver. Distinct batches below use disjoint sets of rectangles, even when roles are exchanged. Cells can still be shared.

* **Extension.** At Dₑ ≥ 87,538 retain any two batches of nineteen with distinct middles and disjoint rectangle sets, supplied by [Study 897](../897/EN.md). There are at least fourteen choices of a third middle for a batch of seventeen avoiding both. At 87,808 there are at least nineteen choices. Different extensions may share rectangles with one another.
* **Distance.** At Dₑ ≥ 86,917 any first batch of nineteen admits a separate batch of seventeen at distance two between middles. At 87,538 there are at least twelve possible new middles. These choices are separate from the preceding three-batch extension.
* **Joint cost.** For a triple of sizes 19, 19, 17 there are at least 750 two-step grid paths labelled by batch pair, after trimming the opposing middle and any common endpoint. Define E to count distinct edges occurring on these paths outside all selected rectangles' synchronous edge sets. Define T to count rectangle pairs from different batches, once per shared cell. Then **T + E ≥ 375**. The number M of mixed two-edge paths coloured by different batches is exactly 4T. The M paths have distinct unordered endpoint pairs. They may overlap the 750 labelled paths.
* **Single pair.** When only two batches are coloured, recompute both quantities. Two batches of nineteen give T + E ≥ 270. Nineteen and seventeen give T + E ≥ 240. An edge counted outside for one pair may belong to the third batch.
* **Petersen test.** For nonadjacent middles, take two direct matches across the trimmed sets. If the common neighbours of the two reversed pairs lie in the same third branch at the root, the ten vertices contain Petersen. The existence of the matches and the branch coincidence are unproved.
* **Global scope.** The extra input D ≥ 28C for C = 290,472,000 based cells gives at least 524 bases for the distance statement and 160 for the triple. Fixing one triple per such base gives at least 60,000 units of T + E with base labels. See §23 for the lower-area alternative. No contradiction to the zero-copy hypothesis has been obtained.

## Verification map

[Base898.lean](Base898.lean) · [P898.lean](P898.lean) · [Axiom reports](build.log) · [Python audit](check.py) · [Check log](check.log)

There are 108 theorem reports. The development imports only Lean Std and its own module. It uses explicit combinatorial data and incidence identities. The translation from a Moore graph to all those data is partly a written proof.

1. Base898 adapts the framework of Study 897 to a threshold of sixteen and a fresh integer certificate. For the test of a meeting, entry and bridge replace the earlier prices. See Study 897 §§12–16 for the distance matrices, pair bills, assignment and capacity identities. Geometry.mixed proves the one-middle exclusion, Geometry.matrix reconstructs the small distance tables, and Sum.master sums the local certificate using Sum.Data and the fringe bound. The earlier [Study 892](../892/EN.md) §§9–11 explains the cycle-distance tests.
2. Flow.Ends, accounted, Site and Ledger specify the transfer from records at endpoints to the larger of the two masses at each middle. Flow.guardLower, lower, Ledger.gate, Bip.dual, Flow.packing and exactSurplus prove the weighted and matching claims. The ceiling in §11 uses the contribution cap 36. The numerical statements in bounds and residual use the integer inequalities without rounding intermediate inputs.
3. Select.Family supplies fresh residual ledgers, their area loss, injective middle labels and decoding of residual matchings into batches avoiding the deletions. Select.extend proves the third selection and Select.remote allows an arbitrary forbidden list of up to 56 cells. Application to a closed grid neighbourhood, validity of the core encoding, the existence of the initial two batches and the star selection input Pick are explained in §§2–5 and 12–13 and the preceding studies. Stars.joint and high verify the four further star selections.
4. Cross.single, trimmed, perRow, buildRows and uniqueBridge treat lists of actual neighbouring cells with a Board interface for row, column and grid completion. Cross.rectangle lower-bounds the row sums. Cross.identified and opposite address possible duplication of mixed paths. The four choices of incident edges per rectangle pair follow from the two synchronous directions and edge ownership.
5. Cross.onlyTwo checks all possible endpoint masks. Cross.charged and pairCost prove the local capacity bounds. Cross.triple and onePair take the incidence covering inequality as an input. The priority rule of §17, the assignment of flags to actual paths and the construction of this covering sum are written in §§14–20. The charge bound alone does not force T to be positive.
6. Cross.reverse constructs the fifteen-edge witness from the branch tags, direct edges and the two paths in §§21–22. The manuscript derives the tags from the distance partition. The lower-area inequality in lowArea uses [Study 886](../886/EN.md) §13 and Study 887 §§19–20. E₀ in that inequality is unrelated to outside edges.
7. The independent checker reconstructs cycle margins and tests actual alignments, 115,992 meetings, 109,620 cell inequalities, 324 quotas, 756 rebates, 1,304 charge profiles and 64 edge masks. It also verifies the reversed configuration against the two-subset graph KG(5,2) and tests matching duality on all 4,096 three-by-four graphs. Price discovery used numerical linear optimization. Verification uses integer and rational arithmetic.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64, commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and digest to the same folder.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay898
cd replay898
sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles both modules in a new temporary directory and compares both verification logs byte for byte. The axiom audit allows only propext, Classical.choice and Quot.sound. No network access or Mathlib is required.

To reproduce the PDFs as well, run `PAGES=1 sh replay.sh` in place of the last command. [render.py](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono, plus the bundled Chinese font. Set DEJAVU to the font directory if needed. It compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). Different font versions can change the pixel digests.
