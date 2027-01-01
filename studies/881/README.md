# Study 881 · A joint bound on nine- and ten-cycles

[入口 · Overview](../../papers/881.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

在假想的 57 度直径二摩尔图中，六圈翻转图的开放分量合计至多有 2,155,576,760 条九圈与十圈。达到这一上界会迫使每个原图五圈的置换都恰有一个三循环和 26 个二循环。文中给出彼得森副本存在的充分条件，尚未证明这些条件必然成立。

## Scope of the results

This AI-assisted working paper has not undergone peer review. All graph claims assume a degree-57 Moore host of diameter two. A and B count unoriented nine- and ten-cycles in the open part of the flip graph. P counts host Petersen copies by vertex set. The bound is

    261(A + B) + 328P ≤ 562,605,534,400.

* [872](../872/EN.md), Sections 2–4 and 8–10, gives the two sliding-window descriptions and the short cycle correspondences. [880](../880/EN.md), Sections 5–7, supplies the eighteen-point chart.
* Sections 7–13 relate chords to short claw orbits, exclude simultaneous short returns, and bound consecutive branch marks along a nine-cycle.
* Sections 14–18 give three integer scores. They can be verified without an optimization solver. Sections 19–21 count all pentagons with multiplicity at fixed points and analyze the integer cap.
* Sections 22–23 give sufficient conditions for positive P and necessary conditions even with just one open colour. Whether the one-colour scenario can be realized remains open.

## Verification

[Lean source](P881.lean) · [Axiom reports](build.log) · [Enumeration](check.py) · [Results](check.log) · [Chart tests](examples.py) · [Results](examples.log)

The 29 Lean theorems are in S881. The formal verification is partial. Section 24 describes the bridge from the manuscript. These are the essential interfaces.

| Namespace | Verified deduction | Inputs established on paper |
| --- | --- | --- |
| Geometry | Exclusions and the four-step obstruction under given incidences | Chart, identities of the meeting points and indexed adjacencies |
| State | Local long-position floor and three scores, including reflection through the score table | Actual marks give legal and compatible masks |
| Track | Every step of the integer potential, telescoping along a walk, nonpositive totals | Encoding each actual nine-cycle as an allowed return with initial run zero |
| Ledger | Finite sums, joint inequalities, copy tests, global cap, and necessary equality conditions | Counts of the same positions in state and track order, cycle and pentagon incidence identities |

In particular, Ledger.Data.same is a hypothesis on reindexing the total scores. Ledger.World supplies the global counting identities. Lean does not construct these records from the Moore axioms.

The independent cyclic check enumerates all 262,144 pairs of binary words directly. It does not use the potential table. The chart test tries closures on 49 chosen partial graphs using fresh meetings where no meeting is present. These tests do not classify all completions. The clauses of Section 10 follow from the geometric proof regardless of further identifications.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay881
cd replay881
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
