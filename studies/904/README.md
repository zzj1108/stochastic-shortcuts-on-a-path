# Study 904 · Pentagon parity across five roots

[研究入口](../../papers/904.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Results

In a hypothetical Moore graph of degree 57 and diameter two, let P count Petersen copies by vertex set. On each open claw track choose a most frequent reversing branch and sum the numbers of positions covered to obtain H. Let L count pentagon labels on cycles of length at least three, with five choices of origin. Let S count rooted branch triples whose permutation is a single 56-cycle.

* **36H + 63L + 144S + 2,700P ≥ 129,405,276,000.** Comparing the five readings of each pentagon and counting incident pairs of marked edges also gives **12H + 1,325L + 392,100P ≥ 1,179,461,556,000**.
* At **P = 0 and L = 871,416,000**, all triple permutations are even, so none can be a single 56-cycle. In particular, neither 37 nor 38 can occur as an original triple score. The lower bound on H increases from 1,953,770,000 to **2,069,613,000** under these two conditions.
* Of this increase, 3,458,000 comes from the table argument. If no row has a transposition and W < 18, even the one possible exceptional row must respect the two run profiles. Restricting to the currently active rows with runs of length 13 forces at least eleven such rows and at least 176 corners. In the minimum case every table has exactly 168.

The proof uses the sign recovery of [Study 359](../../papers/359.md) §1, rederived in §5, the switching count of [Study 902](../902/EN.md) §§10–12 and the reverse runs of [Study 903](../903/EN.md) §§2–7. The estimates still permit P = 0. Neither a positive lower bound on P nor existence of a degree-57 Moore graph is proved. This AI-assisted working paper has not been peer reviewed.

## Verification scope

[P904.lean](P904.lean) imports only Std. [build.log](build.log) gives 73 theorem dependency reports. The audit accepts only propext, Classical.choice and Quot.sound. The proof starts with explicit combinatorial data. The right column records the parts of the graph argument that still require a written proof.

| Sections | Lean entry points | Supplied by the written argument |
|---|---|---|
| 2–6 | Sign.pair, rowParity, recover, turnTax, allSlots, markedTriple, degreeSum, fromCounts | Construct the tables, factor the sign of arc reversal, identify the five conjugate or inverse readings, supply matching signs, even degrees and the incidence equalities |
| 7–12 | Colour.budget, totals, uniqueRepeat, shortPair, constantSide, case6 through case17, bigChanges, estimates | Extract colour occurrences and cyclic runs, identify the matchings between two sides and assemble the inequalities in Lap |
| 13–15 | floorSum, fCharge, splitTwo, more, account, lowCase, Isolation.profile, three, four | Sort the laps by length, connect the three sides to actual row readings and supply Reading.normalSide |
| 16–20 | Isolation.inherited, paired, missing, obstruction, atMostOne, recovered, few, tableLine | Pair reverse runs, obtain Layout.partners, restrict turns to the active set at each label and supply Layout.sites and the counts of Table |
| 21–23 | allTriples, tables, fromCounts, main, noSpanning, parityLine, endpoint, positive | Count the three appearances of each triple, the ten roots per copy and the cross-root switch, and construct Census |

In particular, the 168-corner estimate and the bounds on S, odd triples and odd pentagons are derived from cycle and incidence data. The code does not construct those data from the graph axioms. The last theorem, positive, requires a strict upper bound which remains unproved.

[check.py](check.py) checks 9,468 small arc tables up to row permutation, 27 local tables of order 56, all 7,776 ordered five-match sequences on three labels, and 32,768 switched sign assignments of order seven. It also tests cyclic words, 451,276 turn cycle types, 504,378 relaxed nonconstant track profiles and 75,547 partitions of 56 with parts at least two. These local checks do not certify realizability in a Moore graph. See [check.log](check.log).

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Put the archive and its digest together and run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay904
cd replay904
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles the Lean file in a fresh directory, reruns the independent checks and compares both logs byte for byte. This part needs neither Mathlib nor network access.

For page checks use `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if needed. [visual.log](visual.log) records 48 RGB digests at 144 dpi. Font versions can affect these digests.
