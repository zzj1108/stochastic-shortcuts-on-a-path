# Study 901 · A global bound on branch reuse

[研究入口](../../papers/901.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Result

Assume a degree-57 Moore graph of diameter two with no Petersen subgraph. For every root and unordered triple of branches, decompose the 168 children into matching tracks. Each start is coloured by the parent of the common neighbour of the children four steps apart. Sum the largest colour frequency **separately on each track** to obtain H.

* Across N = 15,975,960,000 positions we obtain **18H ≤ 11N**, so H ≤ 9,763,086,666. On average at most 308/3 positions are covered per triple. At least 320,186 triples have coverage at most 102. The result requires no area or equality hypothesis.
* At period four, ten hits force two maximal runs of eight in other triples. Each output has at most two possible sources. Nine hits force a recoverable maximal seven-run. A uniform translation by three prevents duplicate charges for the forced misses.
* For the invariant split of [Study 900](../900/EN.md), equality at 48 on the eighteen indices forces a single remaining six-cycle. Four readings of its 24 children leave two residual twelve-cycles. Any fifth branch accounts for at most twelve of the 24 tests across the four readings. The full pattern with eleven special four-cycles and two tight six-cycles using a common outside branch occurs on at most 26,501,884 rooted triples.

The mean is not a pointwise cap. The local classification is conditional on equality. The paper neither proves realizability nor establishes a positive global lower bound on Petersen copies. This is an AI-assisted working paper without peer review.

## Scope of the formal checks

[P901.lean](P901.lean) imports only Std. The [log](build.log) reports 61 theorems, including graph and list arguments adapted from Study 900. The auditor permits only propext, Classical.choice and Quot.sound. The finite chart declarations use kernel reduction.

| Manuscript | Lean entry points | Supplied in the written proof |
|---|---|---|
| §§2–5 | mate, third, reverse, mergeMiddle, spacing, nineBan, flat, strideBound | Cyclic child lists, opposite edge correspondence and its bijection |
| §§6–9 | Charts.allFour, nine, blockedArm, profile, compareCycle | Special contacts, one-arm lemma and identification of comparisons |
| §§10–13 | Charts.tenPaths, Charts.ninePath, Charts.pathEdges, Charts.runHits, Charts.openEight, Charts.sevenEnds, offsets, gapsFit | Normalizing and labelling the chart, reconstructing a source, translating run starts and constructing the lists |
| §§14–16 | faceCharge, sumCharge, countSlots, concentration, degree57, atLeastFour, manyTriples | Face.form hypotheses, switching totals, injection records and grouping of tracks by triple |
| §§17–22 | smallerPart, largerPart, strideTight, antipodal, adjacentMisses, Charts.allSix, Charts.residualCycles, twoSteps, independent12, contacts, maxThrees, grouped | Invariant split, graph realization of the finite labels, block decomposition and grouping into fours |

The reconstruction and incidence constructions have written proofs. The global Lean theorems take explicit input records. There is no end-to-end formalization from the bare Moore graph axioms. Earlier arguments used in the paper are [Study 881 §7](../881/EN.md), [Study 883 §§4, 7, 10–11, 17](../883/EN.md) and [Study 900 §§18–22](../900/EN.md).

[check.py](check.py) rebuilds the finite charts by merging hit endpoints, follows their matchings, recovers sources and residual cycles, enumerates legal nine-position partitions and binary masks, and evaluates 308,832 long-track count profiles. The finite checks in [check.log](check.log) concern local data and arithmetic.

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Place the archive and its digest in a directory, then run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay901
cd replay901
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles in an empty temporary directory, reruns the independent checks and compares both logs byte for byte. It needs neither Mathlib nor network access.

For page reproduction run `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if necessary. [visual.log](visual.log) records 48 RGB digests at 144 dpi. Font versions can affect these digests.
