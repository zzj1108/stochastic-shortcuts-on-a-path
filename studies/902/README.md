# Study 902 · Branch reuse and pentagon orbits

[研究入口](../../papers/902.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Two bounds on the same count

Assume a degree-57 Moore graph of diameter two. Count Petersen copies by vertex set, writing P for their number. At each root and unordered triple of branches the child matchings form tracks. On each track of period at least three select its most frequent reversing branch independently. H is the total number of positions covered. L counts labels on cycles of length at least three in the pentagon permutations, with all five origins.

* Symmetric tables of reverse arcs at a fixed branch pair give **H + 2L + 60P ≥ 3,527,160,000**. Each table has 55 rows. Without a transposition its total score is at least 2,040, five units above the sum of the individual minima.
* Counting marked centres at distance two on the hexagon and sliding along a pentagon gives **120H + L + 4,320P ≤ 1,150,269,120,000**. Section 25 also retains a correction for nine-hit and ten-hit tracks.
* The odd size of the pentagon permutations gives **L + 180P ≥ 871,416,000**. At P = 0 the upper bound for H drops from 9,763,086,666 in [Study 901](../901/EN.md) to **9,578,314,200**. At least 270,937 rooted triples have coverage at most 100 out of 168. There is no such cap on each individual triple in this argument.
* If P = 0 and L = 871,416,000, the lower bound is **H ≥ 1,784,328,000**. This value depends on the second equality. More generally, proving H + 2L < 3,527,160,000 would force a Petersen copy. The strict inequality remains open.

This AI-assisted working paper has not been peer reviewed. The estimates are compatible with P = 0. They do not settle the existence of either a Petersen subgraph or a degree-57 Moore graph.

## Scope of the formal checks

[P902.lean](P902.lean) uses only Std. The [compiler log](build.log) reports dependencies of all 79 theorems, including lemmas reused from earlier work. The audit permits only propext, Classical.choice and Quot.sound.

| Sections | Selected Lean declarations | Steps supplied by the mathematical argument |
|---|---|---|
| 2–6 | mate, reverse, shortSide, lowerTrack, Joint.supportingLines, Joint.splitTriple | Construct cyclic lists, count Petersen roots and pentagons, group tracks by triple |
| 7–9 | Joint.threeRuns, Joint.fourRuns, Joint.incident, Joint.oddRegular, Joint.twoRows, Joint.fiveUnits, Joint.partialLine, Joint.damagedPair | Identify the symmetric table with the three sides, supply its row classes, edge counts and incidence totals |
| 10–14 | forcedLink, childClash, childCount, tripleAtFour, threePrice | Switch roots, count marked pairs, identify the special arm and its contacts |
| 15–19 | Slide.six, Slide.turnBound, twoDirections, Colour.bothEnds, Binary.potential, Binary.cycle | Identify slides with directed pentagon steps and assign the local fees to tracks |
| 20–24 | strideBound, gapSlots, Binary.eightSlack, ordinaryPrice, highProfiles, trackPrice | Identify maximal runs, allocate disjoint windows and reconstruct sources using Study 901 |
| 25–27 | priceSum, sandwich, copies, degree57, distribution, positiveTest, Joint.lower57, Joint.reverseTest | Assemble the population and incidence records and identify the two formulas for L |

In particular, Ledger takes the switching, transfer and source counts as inputs. Evidence and Ordinary encode local track conditions. Joint.Account includes the per-table guarantee proved by cases in §§8–9. Lean verifies the stated implications, with separate proofs of local ingredients. A construction of all these inputs directly from an arbitrary Moore graph is still missing from the formalization.

[check.py](check.py) reconstructs the slides and their inverses, checks 4,096 mark and long-edge patterns, recovers the potential from 64 arcs, and examines 75,547 period partitions. The [results](check.log) test local arguments and numerical constants. They do not search over all possible host graphs.

Earlier arguments are in [Study 872](../872/EN.md), [Study 883](../883/EN.md) and [Study 901](../901/EN.md).

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Place the archive and its digest in a directory, then run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay902
cd replay902
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles in an empty temporary directory, reruns the independent checks and compares both logs byte for byte. It needs neither Mathlib nor network access.

For page reproduction run `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if necessary. [visual.log](visual.log) records 56 RGB digests at 144 dpi. Font versions can affect these digests.
