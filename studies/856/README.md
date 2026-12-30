# Study 856 · 混合匹配的下界与二循环判据

Zijia Zhang · 2026-12-30 · AI 辅助研究稿，未经同行评审 · AI-assisted working paper, not peer reviewed

[中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](P856.lean) · [公理报告](build.log) · [独立程序](check.py) · [复算记录](check.log) · [逐页校验](visual.log)

## 主要结论

对假设存在的参数 (3250,57,0,1) 的图，固定一条定向基边。任取 56 列上的平衡七元标号，混合行对至少 136 对。此界排除了第855篇的取等候选。是否能达到 136 尚未判定。

同一匹配从同一列出发连续作用两次。第一次换色且第二次恢复起始颜色记为命中。用第12节指定的五套标号，命中至少三次恰好识别二循环起点。每条无向基边及每个行对各取一个方向，全图通过判据的起点总数等于彼得森副本数的 30 倍。

混合对数无法直接替代命中次数。第16–18节的 56 张关联表在七套指定标号下均有 1540 对混合匹配，且没有二循环。它们满足一步互逆、拉丁和符号条件，但绕行全部与直达重合，违反第1节式 (1)。本文未证明真实图上有起点达到三次命中。

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Run from the repository directory or extract proof.zip to an empty directory. The archive checksum is in proof.zip.sha256 alongside it.

```sh
sh replay.sh
PAGES=1 sh replay.sh
```

The first command verifies SHA256SUMS and compiles Lean from source in a temporary directory. The standard-library Python program audits the Lean axiom reports and runs the separate finite checks. Both logs must match the recorded files. The kernel computations can take a minute or longer. No Mathlib, optimisation library, network access or solver output is needed.

The second command additionally regenerates both 20-page papers and compares 40 raw RGB page digests at 144 dpi. Reference packages are PyMuPDF 1.26.6 and fonttools 4.61.1. The default DejaVu directory is /usr/share/fonts/truetype/dejavu. Set DEJAVU to another directory containing DejaVuSans.ttf, DejaVuSans-Bold.ttf and DejaVuSansMono.ttf if necessary. Rendering environments can affect pixel digests.

## What Lean proves

| Sections | Principal declarations | Formal content |
| --- | --- | --- |
| 3–5 | massMoment, disjoint, normalise, equality128 | Derive the modular moment and zero shift from the scalar count identities. Check the possible normalisations and the direct contradiction between 12 and 6. |
| 5–7 | sizes, floor0 through narrow2, shiftSame, shiftOpp1, shiftOpp3, target | Check all 25 assignment inequalities on 24 permutations. Enumerate the four-entry multisets, the two triples of shifts and the five remaining output histograms. Each digit stores a count below 16. |
| 8 | wordSize, check0 through check4, sumHead, sumTerms, chargeWords, rejectFive | The kernel checks all 912 candidate words per shift pair. The summation lemmas rule out any list with the stated 56 uniform readings and the required outputs. |
| 9–11 | exceptional, orbit7, zeroTight, noHub, restrictX, pointCost, totalCost, incidenceBound, globalTriples | Check how the two residual frequency functions imply translation invariance, then the modular deduction and incidence arithmetic. The final bound uses explicit incidence hypotheses and sums over an arbitrary list of high vertices. |
| 12–15 | balanced, collisions, fiveTest, pureMiss, permutationDetection, twoPanels, forcedShift, simultaneous, sevenTotal | Check the labellings and prove the detector for any fixed-point-free self-map of the 56 positions. Check the repeated difference and the numerical simultaneous bounds. |
| 13–14 | swapCount, swapMajority, edgeTally, petersenTotal | Arithmetic consequences of the swap estimates, endpoint counts and incidence counts supplied by the written proofs. |
| 16–18 | seed, noIntercalate, tweaks, paritySums, noPeriod | Check the seed permutations, their relative squares, the sign vectors and the absence of a nontrivial period in the remaining offsets. |

The source contains 60 theorems with individual axiom reports. The script rejects proof placeholders and checks each reported dependency against propext, Quot.sound and Classical.choice. This is a partial formalisation. The full reduction from a host graph is a mathematical proof in the paper. In particular, the use of Study 855, the route counts, integral divisibility, decomposition into assignments, reduction to the eight readings, the derivation of the incidence hypotheses, the ten-vertex identification, the optimality argument for threshold rules and the full block construction are written arguments.

## Independent finite checks

The separate checker uses ordinary integer histograms in place of packed digits. In the final five cases it permutes the remaining outputs to reconstruct the last four readings, reversing the enumeration in Lean. It checks 172,480 possible two-step triples with the first step nontrivial, and the swap counts for a representative starting point. On the Petersen and Hoffman–Singleton graphs it builds ten-vertex subsets and tests the induced degree pattern for every directed base edge. The two orientations give 60 counted starts per copy in that check. It expands all 56 simultaneous tables and verifies three parity directions, inverse readings and 10,780 mixing tests in the example.

## Earlier inputs

[Study 401](../../papers/401.md) · [Study 853](../../papers/853.md) · [Study 854](../../papers/854.md) · [Study 855](../../papers/855.md)
