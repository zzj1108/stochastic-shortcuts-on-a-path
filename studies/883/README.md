# Study 883 · Long claw orbits and reversed matchings

[入口 · Overview](../../papers/883.md) · [中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Archive](proof.zip) · [Digest](proof.zip.sha256)

在假想的 57 度直径二摩尔图中，按反向匹配连续保持的步数控制周期至少五及至少六的爪位置。无彼得森副本且每个五圈恰有一个三循环和 26 个二循环时，V 的必要下界增至 3,598,625,334。本文没有证明全图必有彼得森副本。

## Statements and inputs

This AI-assisted working paper has not undergone peer review. Let P count Petersen copies in the host, N = 2,662,660,000 − 10P, and V count open claw positions of period at least five. L counts long pentagon positions. Its share from claws of period at least five is Lᵥ. For r ≥ 4, Xᵣ counts r successive directed arcs reversed by a single other matching and visiting at least five distinct labels. Walks may wrap.

    Xᵣ ≤ V ≤ Xᵣ + (r − 1)Lᵥ
    7N ≤ 3Xᵣ + 3(r − 1)L

The five-step count separates simple paths from fully reversed five-cycles. In the Petersen-free case a second obstruction bounds the number of incidences between periods three and six. At minimum L, if V comes only from period six, at least 338,884,000 unordered pairs of fully reversed six-cycle sides are required.

* [872](../872/EN.md), Sections 2–4 and 8–10, supplies the state and orbit representations.
* [873](../873/EN.md), Sections 3–5 and 13, describes the two grid readings and the 21-point chart.
* [881](../881/EN.md), Sections 7–9, excludes alternating triples of threes and forces long positions at adjacent threes.
* [882](../882/EN.md), Sections 5–8 and 22, gives the 4,4 pairing and the previous bound in the minimum branch.

## Verification

[Lean](P883.lean) · [Axiom reports](build.log) · [Counting checks](check.py) · [Results](check.log) · [Chart and table tests](examples.py) · [Results](examples.log)

There are 41 theorem reports in S883. The formal verification is partial. The following interfaces connect the paper proofs to the formal deductions.

| Namespace | Checked in Lean | Established by the manuscripts |
| --- | --- | --- |
| Matches and Chart | Lap inversion, common-neighbour collapse, stride exclusion, ten-point incidence pattern | Matching coordinates, distinctness, actual labelled edges and interpretation of Ten as Petersen |
| Four | Bounds for a constant or split column, cyclic comparison, local packing arithmetic | Coding the fourth branches, special orbits propagating at adjacent centres, relation to 3,4 counts |
| Six | Independence bound, cyclic changes, implications for the six-period record | Indexing the two nine-cycles, applying the ten-point obstruction to constant strands, construction of Six.Row |
| Runs | Uniform estimates for finite lists of pieces and sides, the split at period six | Identification of reverse colours with grid matches and partition into maximal runs |
| Ledger | Counting identities as inputs, summation of local bounds, conditional estimates, numerical thresholds | Construction of Family and SixFamily including the loss partition and incidence counts |

The host axioms alone are not the Lean input. The record hypotheses, including Six.Row.two and Six.Row.three, are justified in the paper. The independent tests enumerate period-four partitions, test a binary subcase at period six, and compare two counting methods on 18 normalized matching systems. The partial charts and test tables do not show that any of these data extend to a Moore host.

## Reproduction

Use the Lean 4.19.0 release (Linux x86_64 commit 6caaee842e94), Python 3.12.16, a POSIX shell and sha256sum. Download the archive and its adjacent digest.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay883
cd replay883
sh replay.sh
PAGES=1 sh replay.sh
```

[replay.sh](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles and rechecks the data in an empty temporary directory and compares three logs byte for byte. The axiom audit permits only propext, Classical.choice and Quot.sound. Normal replay requires no network or Mathlib. The optional last command also regenerates both PDFs via [render.py](render.py) and compares 48 RGB page digests at 144 dpi with [visual.log](visual.log). This uses PyMuPDF 1.26.6, fonttools 4.61.1, DejaVu Sans, Sans Bold and Sans Mono and PyMuPDF's bundled Chinese font. Set DEJAVU to the font directory if required. Other fonts or releases may change the pixel digests.
