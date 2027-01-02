# Study 899 · Shared endpoints and reversed paths

[研究入口](../../papers/899.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## What changes

Assume a Petersen-free degree-57 Moore graph of diameter two. At one base take three batches of sizes 19, 19, 17 with distinct centres and disjoint selected rectangle sets. [Study 898](../898/EN.md) supplies these at weighted area Dₑ ≥ 87,538 using the conventions of [Study 887](../887/EN.md) and [Study 897](../897/EN.md).

Count T by shared cells between selected rectangles of different batches and E by distinct grid edges on the original trimmed crossings owned by none of the selected rectangles. Put J = T + E. The count M of mixed endpoint pairs is 4T.

* **Joint cost.** J ≥ 506, up from 375. Equivalently M + 4E ≥ 2,024. Holding the colours fixed, keep one batch on the left, delete the shared right column from one product and account for distinct edges at each middle. Exchange the two large batches and take the stronger bound.
* **Reversal tests.** At least 154 directed crossings have a grid reverse under the complete matching at nonadjacent centres. The two new endpoints need not be selected. For J ≤ 528 every pair of centres is nonadjacent and the total reaches at least 484.
* **Low cost.** J ≤ 512 forces a six-cycle alternating between the centres and the three distinct shared endpoints. At least 152 unordered tests have all four endpoints selected. At J = 506 there are at least 293 and two opposite-pair tips of the six-cycle must be selected. Count tests with the batch pair label. The directed and unordered counts overlap.
* **Global condition.** If in addition D ≥ 28 × 290,472,000, at least 160 bases qualify by Study 898. With one choice per base, the sum of J is at least 80,960. This sum retains base labels.

An equal-branch reversal gives Petersen. No upper bound contradicting the joint cost or argument forcing such an equality is known from this work. The positive global lower bound remains open.

## Proof audit

[P899.lean](P899.lean) is self-contained over Std. The list-pruning and bridge-uniqueness arguments are adapted from Study 898. All 47 theorem dependency reports are in [build.log](build.log).

| Proof step | Lean entry points | Supplied inputs |
|---|---|---|
| Neighbourhood matching, branches and Petersen | mate, third, reverse, differentBranches, tips | Adjacency, girth and common-neighbour conditions, incident edges |
| Reversed crossings | manyTests, tableTests, rowBudget | Grid route and coordinate conditions, eligible indices, sizes after removing non-grid mates |
| Charging | simpleKeys, edgeBound, endpoint, hub, pay | Oriented incidences, endpoint fee lists, cell products, partition of routes |
| Two products and the six-cycle | bigProduct, cutProduct, anchor, noCut, hexagon, combined | Trimmed product data and the shared column condition, hexagon incidences |
| Integer range and totals | frontier, selected, ordered, global | Aggregated counts and stated multiplicity relations |

The proof of Petersen needs no vertex tags. The passage from an arbitrary hypothetical Moore graph to all of these input records still uses the written argument. In particular the code does not construct the batches or allocate every charge from raw graph axioms. Kernel evaluation checks the 360 integer pairs in the frontier. [check.py](check.py) independently enumerates three direct counts, prices the profiles and checks the ten-vertex construction on two smaller graphs. See [check.log](check.log).

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Download the archive and digest to the same folder.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay899
cd replay899
sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in a new temporary directory and compares both logs byte for byte. The audit allows only propext, Classical.choice and Quot.sound. No network access or Mathlib is required.

Use `PAGES=1 sh replay.sh` for a fresh PDF rendering and comparison of 48 RGB page digests at 144 dpi with [visual.log](visual.log). [render.py](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if needed. Different font versions may change the digests.
