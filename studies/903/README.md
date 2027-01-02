# Study 903 · Turns in reverse matching tables

[研究入口](../../papers/903.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Reproduction archive](proof.zip) · [Digest](proof.zip.sha256)

## Results

Assume a degree-57 Moore graph of diameter two. Count Petersen copies by vertex set (P), covered positions after selecting a most frequent reversing branch on each open claw track (H), and pentagon labels of period at least three with five origins (L). These are the counts of [Study 902](../902/EN.md).

* The score of a table at a fixed branch pair is at least **2,068**, including six units per transposition inside a row. This raises the global lower bound for **H + 2L + 60P** from 3,527,160,000 to **3,575,572,000**.
* The second estimate gives **9H + 40L + 2,970P ≥ 52,440,570,000**. If P = 0 and L = 871,416,000 then H ≥ **1,953,770,000**. The numerical lower bound depends on both conditions.
* With those two conditions a rooted triple scoring 37 forces nine distinct triples scoring at least 39. At most 47,547,500 rooted triples can score 37. Sections 20–22 account for the possibility that several sources share a receiver.

The bounds still permit P = 0. Neither a positive lower bound on P nor existence of a degree-57 Moore graph is proved. This AI-assisted working paper has not been peer reviewed.

## Verification scope

[P903.lean](P903.lean) imports Std. [build.log](build.log) records all 55 theorem dependencies. The audit accepts only propext, Classical.choice and Quot.sound. The following entries distinguish the verified implications from their mathematical inputs.

| Sections | Lean entry points | Supplied by the written argument |
|---|---|---|
| 2–7 | Arcs.backward, uniqueTurn, fixed, opposite, reversePath, oddBudget, arms | Build the arc decomposition from child matchings, identify turns with pentagon laps, translate the three paths into disjoint label lists |
| 8–10 | Arcs.tri, noThird, neighbourFour, digon, notShort, Second.partialLengths | Read the cyclic runs, populate Fan and its coverage alternatives, identify the two shorter laps |
| 11–15 | First.triangle, green, amber, neutral, Second.triangle, separated, rowLines | Assign the weights on actual corners, group by row and transfer the local cases to the fields of Row |
| 16–18 | tableLines, exc14, constant14, classify, smallRows, tightCount, oddBlock, improve | Assemble common row and label totals, connect the length-14 cases to Row.isolate, restrict turns to the invariant set and supply its cycle counts |
| 19–23 | rooted, main, threshold, edgeCase, Joint.recipient, Joint.pressure, Joint.extremal | Count the graph incidences, use the 37-point case of Study 902 §6, construct the records and allocate them to distinct receiving runs |

In particular, Table aligns the two weight sums and the label and row populations. Isolated requires the restricted cycle data in the tight case. The proofs do not yet construct these records from bare graph axioms.

[check.py](check.py) independently enumerates 9,468 arc tables of orders 4–6 up to row permutation. The key two-run and three-run hypotheses do not occur in that sample. Four seeded completions, including two of order 56, exercise them. They are local tables with no claim of realizability in the host. The script also checks cycle partitions, arm triples, row bounds and numerical totals. See [check.log](check.log).

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Put the archive and its digest together and run

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay903
cd replay903
sh replay.sh
```

[replay.sh](replay.sh) verifies [SHA256SUMS](SHA256SUMS), compiles the Lean file in a fresh directory, reruns the independent checks and compares both logs byte for byte. This part needs neither Mathlib nor network access.

For page checks use `PAGES=1 sh replay.sh`. The [renderer](render.py) uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold, Sans Mono and the bundled Chinese font. Set DEJAVU to the font directory if needed. [visual.log](visual.log) records 48 RGB digests at 144 dpi. Font versions can affect these digests.
