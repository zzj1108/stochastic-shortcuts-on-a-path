# Study 896 · Nineteen endpoint matches in the 19-core

[入口 · Overview](../../papers/896.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Replay archive](proof.zip) · [Digest](proof.zip.sha256)

## Result and hypotheses

Suppose a Petersen-free degree-57 Moore graph of diameter two exists. At a fixed base edge use the six rectangle types of [Study 887](../887/EN.md) and the partner graph of [Study 895](../895/EN.md). Intersecting rectangles are partners when both axis supports differ. The area Dₑ counts weights 45, 40, 48, 50, 60 and 72 in type order. A record at middle z uses the sending owner of zp and a partner receiver containing p and avoiding z. Both rectangles lie in the 19-core.

For **Dₑ ≥ 87,125**, nineteen distinct endpoints can be matched to nineteen distinct receivers at a common middle in this core. The matching uses at least ten senders and creates at least 162 mixed endpoint pairs. This proves existence of a choice that survives from the 18-core. There is no universal guarantee for a matching fixed in advance.

The local thresholds apply separately. The last column additionally assumes D ≥ 28C, where D sums Dₑ over all bases and C = 290,472,000 counts based cells.

| Dₑ at least | Joint selection in one 19-core | Minimum bases under D ≥ 28C |
| ---: | --- | ---: |
| 87,125 | One matching and four stars using 186 distinct rectangles | 403 |
| 87,621 | One matching and four stars using 193 distinct rectangles | 111 |
| 87,765 | One matching and four stars using 195 distinct rectangles | 26 |
| 87,773 | After any nine rectangle deletions and fresh peeling, the 186-rectangle selection still exists | 22 |
| 87,808 | At least 74 record-disjoint matchings across the base and at least 14 qualifying middles | 1 |

At 87,808 either one middle admits twenty matches or at least 464 middles each admit nineteen. Hitting all size-nineteen matchings in the fixed core takes at least 1,390 record deletions. Distinct batches may use the same rectangles. Repeated records are forbidden, with a record identified by base, middle, endpoint and receiver. Distinct rectangles may intersect.

Globally D ≥ 28C forces at least 6,771,728 batches and 1,261,401 qualifying based middles. This input holds for R = Δ = 0 by [Study 886](../886/EN.md) §13 and Study 887 §§19–20. Without the area hypothesis, failure everywhere forces 16R + 54Δ ≥ 380,133,000 + E in the notation of those papers. Neither four-star coexistence nor the case of zero Petersen copies is excluded.

## Verification map

[Lean source](P896.lean) · [Axiom reports](build.log) · [Independent checker](check.py) · [Check log](check.log)

The proof imports Std and has 82 theorem reports. The new step separates type 35 on the fringe and charges a core-fringe pair by both types together. Integer tables are printed in §§11–13. Price discovery used linear optimization. Reproduction uses exact arithmetic.

1. Geometry.mixed formalizes short-route exclusion from girth and unique ownership. Geometry.threeFree handles the last two column permutations. The grid, unique ownership, transposition argument, physical slots and the derivation of the supplied incidence data are in §§2–10.
2. Flow.weights checks the weight bounds. Flow.triple and correction control the shift at multiplicity three. Flow.marks checks the 162 quotas. Flow.Ends supplies assignment and loss data. The inequality Flow.accounted follows by summing the two groupings in §10. Flow.lower sums the quota bounds.
3. Sum.Pair supplies legal distance profiles, with Geometry.matrix and Sum.rawPair for their tests. Sum.counted proves the cell demand identity, and Sum.cell uses two successive worst choices and six kernel-checked slices. Sum.Data provides the meeting, payment and capacity identities including reserved labels. Sum.master applies the peeling bound. The translation of occurrences into these identities is in §§12–16.
4. Flow.Site supplies a simple record graph with endpoints, owner projection, support and load bounds. Flow.receiver and Ledger.gate derive unit receiver capacity from the receiver size and per-record conditions. Bip.dual proves the matching-cover implication. Flow.deletion, restricted, unblocked and packing prove the existence of lists of exact size-nineteen matchings with no repeated edge at a site. Flow.exactSurplus and dense sum the bounds. The Lean quantity R is the scaled sum of local surpluses, distinct from the long-period count R of §23.
5. Flow.atBase and manyOrTwenty treat a high-area base. Flow.afterRemoval takes a residual ledger with its area loss. Stars.universal, avoid and high use the star availability interface Pick from [Study 892](../892/EN.md) §§19–20. Initial deletion and repeeling precede the fixed-core star selections. Core nesting, incidence constructions, the correspondence to actual host rectangles, the star availability input and the earlier global inequality are justified in the manuscript and cited studies. This is a formal proof from the specified interfaces. End-to-end formalization from raw Moore graph axioms remains open.
6. The independent checker enumerates the cycle margins, actual alignments, unused pair pools, 115,992 meeting profiles, 131,544 cell tests, 37 triple assignments and 30 star reservation cases. It also tests the mixture reduction on 18,564 small multisets and matching duality on all 4,096 three-by-four graphs. The additional small tests supplement the general proofs.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay896
cd replay896
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
