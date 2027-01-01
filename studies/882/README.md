# Study 882 · Upper bounds for long claw orbits

[入口 · Overview](../../papers/882.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

研究假想的 57 度直径二摩尔图。本文给出长爪位置总量 U 的条件上界。若没有彼得森副本且每个五圈置换都有一个三循环与 26 个二循环，则至少有 2,865,990,400 个爪位置的周期达到五。全文未证明无条件的彼得森副本正下界。

## Scope of the results

This AI-assisted working paper has not undergone peer review. Throughout, P counts Petersen vertex sets in the hypothetical host and N counts states in a union of whole open components. Globally N = 2,662,660,000 − 10P. Counts U and V refer to positions with claw period at least four and five respectively. L counts positions with pentagon period at least three. J counts those in L whose central edge has both claw periods four.

* [Study 872](../872/EN.md), Sections 2–4 and 8–10, and [Study 873](../873/EN.md), Sections 3–5, give the window and grid descriptions. [Study 881](../881/EN.md), Sections 6–13, gives the restrictions on period three.
* Sections 5–8 exclude simultaneous short returns at a paired occurrence of two period-four claws. Sections 9–15 prove five conditional upper bounds for U. If J + V is at most 1,420,085,333, then U is below 6,390,384,000. If J + V is below 1,597,596,000, then P is positive.
* Sections 16–21 track alternation and bound its multiplicity. With O the sum of the remainders of individual window counts modulo four on orbits of period at least five and D counting double-long pairs, the bound is

      8N + O + 8D ≤ 8L + 5V.

* Sections 22–23 analyze the extremal pentagon branch and exhibit a set of relaxed totals that still passes. Neither sufficient condition above has been proved inevitable.

## Verification

[Lean source](P882.lean) · [Axiom reports](build.log) · [Enumeration](check.py) · [Results](check.log) · [Local tests](examples.py) · [Results](examples.log)

The file contains 39 theorems in S882. Formal coverage is partial. The records in Ledger encode interfaces to the proofs in the manuscripts.

| Namespace | Verified deduction | Inputs established on paper |
| --- | --- | --- |
| Geometry | Closure of a ten-label path, the four-cell obstruction and the no-four-run contradiction | Which neighbours and return paths the grid and the nine-window chart supply |
| State and Track | Mask bounds, all transitions of the signed certificate and the nine-step return | Mark and branch restrictions and the encoding of a real track |
| Tail | Overlap implications, exclusion of different owners at a shared endpoint, cyclic counts and spacing bounds | Preservation of periods, choice of owners, shared flip neighbours and construction of retained starts |
| Ledger.Local | A receiving bound on every legal ternary word by checking all 729 inputs | Each deletion has a receiving word, with at most one incoming charge per candidate centre |
| Ledger | Global inequalities, conditional positivity and extremal numerical consequences | Equality of score totals in Data, orbit and edge counts in Family, and the receiving list and partition in Packed |

Lean does not construct these records from the host axioms. In particular the bounds on real graphs depend on the paper proofs that supply the records. The direct enumeration of 262,144 pairs of binary words is independent of the Lean potential. The small grid tests concern the proposed closures of the displayed chart only. No claim about all possible completions follows from those tests.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay882
cd replay882
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
