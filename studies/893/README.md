# Study 893 · Mixed two-step paths and four stars in the 19-core

[入口 · Overview](../../papers/893.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Scope and main result

Assume a hypothetical Petersen-free degree-57 diameter-two Moore graph. Use the six rectangle types of [Study 887](../887/EN.md) and the ordinary 19-core at a fixed base, retaining the original core labels after deletions. At a cell z, a sending core rectangle owns a step from z to p. A receiving core rectangle contains p and avoids z. External means outside the receiver's grid cells. One coordinate may still lie on its support.

A matching selects distinct senders and distinct receivers. The two sets are disjoint because of z. Under the partner rule the two rectangles of every record must also be partners. Endpoints selected at one middle cannot be adjacent or joined by any other short route. All pairs of the selected endpoints are therefore used by mixed two-step paths.

With the additional input D ≥ 28C from [Study 892](../892/EN.md) §3, we obtain these lower bounds across the based grids.

| Rule | Size tested | Middles reaching size | Distinct selected endpoint pairs at all middles |
| --- | ---: | ---: | ---: |
| Partner | 4 | 700,272 | 80,531,185 |
| External | 9 | 2,030,755 | 548,303,670 |

At least 101 bases each have weighted area at least 87,638. Each such base allows either of the following selections in the same 19-core. The matching uses one common middle. All 190 rectangle vertices within a row are distinct. Grid cells may be shared. The two selections may reuse rectangles.

| Matching | Reserved rectangles | Leaves of disjoint stars taken afterwards |
| --- | ---: | --- |
| 9 external matches | 18 | 43, 42, 44, 39 |
| 4 partner matches | 8 | 51, 44, 44, 39 |

If one first chooses the original 54, 49, 44, 39 stars of Study 892 and removes their centres, at least 13 middles still admit nine external matches. Their rectangles may include earlier leaves.

The matched endpoints can be in different receivers. A separate obstruction in §23 needs at least five of them in one 6 by 6 support to exclude an additional doubly alternating placement on at least one block. No forced concentration of this kind is proved. Coexistence of four stars and the general Petersen-free case are both unresolved. The global area input follows in the pentagon minimum case with R = 0 by [Study 886](../886/EN.md) §§13–14 and [Study 887](../887/EN.md) §§19–20.

## Proof map and verification boundary

[Lean source](P893.lean) · [Axiom report](build.log) · [Independent checks](check.py) · [Check log](check.log)

Lean imports Std and reports on 48 theorems. The manuscript gives the reduction to the finite records. The file proves deductions from those interfaces, without constructing all records from Moore graph axioms.

1. Geometry.mixed uses distinct edge owners and the triangle and square exclusions. Geometry.threeFree checks the two remaining order patterns of §9. The matching geometry, cell multiplicity, the cyclic-coordinate interpretation and edge ownership are supplied by §§2–9.
2. Bip.combine and Bip.dual prove the cover and matching lemma for finite lists of bipartite edges with natural-number labels. Flow.charge, sumLimit and round prove the weighted rounding step from the two vertex load bounds. A returned matching need not be maximum. All the lower bounds remain valid for a maximum matching. Geometry of actual records gives the required link labels, row and column bounds and the distinct endpoints. The counting interpretation of pairsUsed and disjointness across middles use §6.
3. Flow.units, marks and largeRow check denominators and rounding. W = 26,771,144,400 clears every link denominator. Flow.Ends records the number of eligible records at small multiplicities or the gross weight and invalid-step losses at large partner multiplicities. Sections 8–11 prove these input bounds. Flow.lower proves the rounded contribution. The partner weight at large multiplicity is summed over all senders at an endpoint before deducting receiver losses.
4. In §§14–18 the two price tables in entry were found with the aid of linear optimization. Lean tests the integer inequalities. The short test prices only minimum internal step counts and equal supports. The remaining tests enumerate nonnegative distance tables from the marginal rows, using [Study 892](../892/EN.md) §§9–11. Geometry.matrix verifies the table parameterization. Sum.Pair records the two axis profiles and their lower bounds. Sum.worst, cell and cells cover arbitrary mixtures of core and fringe types. Sum.Data supplies the incidence identities and available capacity from the manuscript. Sum.master gives the inequality before transferring weights.
5. Flow.Ledger aligns the cells and supplies the equality of outgoing and incoming total weights by reindexing the same records. Flow.main combines the inequalities and constructs a matching list. The two case theorems and countAll give the site and pair floors. Flow.deletion and spread check numerical consequences. Blocks checks the parity-block counts given the marks and capacities. Stars.avoid uses the three explicit cuts in Pick from Study 892 §§19–20. Stars.afterCenters uses the area loss for four deletions. The original peeling process and the earlier selection theorem are used as mathematical inputs.
6. The independent checker rebuilds margins from subsets. It constructs transport tables by row compositions, checks actual cycle alignments and builds endpoint pools directly. It tests all 231,984 coloured meetings without the early shortcut and 27,216 cell inequalities with exact arithmetic. It also checks every three-row internal assignment, parity distributions, the two selection orders and 4,096 small bipartite graphs. The small graph check is supplementary to the general proof of Bip.dual.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay893
cd replay893
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares two logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
