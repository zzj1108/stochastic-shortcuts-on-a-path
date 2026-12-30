# Study 855 · 七元标号下的运输匹配与独立集

Zijia Zhang · 2026-12-30 · AI 辅助研究稿，未经同行评审 · AI-assisted working paper, not peer reviewed

[中文](ZH.md) · [English](EN.md) · [中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](P855.lean) · [构建记录](build.log) · [独立复算](check.py) · [复算记录](check.log) · [逐页摘要](visual.log)

## 结论与边界

在假设存在的参数 (3250,57,0,1) 的图中，固定一条定向边，取其 56×56 网格。给列任意平衡七元标号。以行作顶点，若两行间的完美匹配不能使七元标号增加一个固定值，就在两行之间连边。所得图的最小度至少四，四度点彼此不相邻，边数至少 128。取等时五度点诱导出一族偶圈，且每圈两种位移类型点数相同。

第1–3节建立网格与模七等式。第4–7节用平方和及三项计数分类四度点。第8–11节同时读取两张表，排除四种交集大小。第12–14节给出总量及取等必要条件。第15–17节检验一张通过 97 格门槛的单表。混合匹配数与奇置换数、彼得森副本数是不同的统计量。

Lean 检查 68 条定理。正文给出从图到能量恒等式、七元组及度数数据的推导。源码对这些输入做形式化推理，未从强正则图定义端到端形式化主定理。文中未主张取等可达、零副本已被排除或图的存在性已判定。

## Reproduction

Use Lean 4.19.0, Python 3.12, a POSIX shell and sha256sum. Extract proof.zip in an empty directory or run in the repository directory.

```sh
sh replay.sh
PAGES=1 sh replay.sh
```

The first command checks the manifest, compiles in a temporary directory, reruns the independent program and compares both logs. It uses Lean Std and standard Python only. The second also rebuilds the PDFs and compares all 36 RGB page digests at 144 dpi. Reference versions are PyMuPDF 1.26.6 and fonttools 4.61.1. Set DEJAVU to the directory containing DejaVuSans.ttf, DejaVuSans-Bold.ttf and DejaVuSansMono.ttf if needed. Font or rendering versions can change pixel digests. The external proof.zip.sha256 authenticates the archive against the recorded digest.

## Formal proof boundary

| Lean declarations | Inputs and scope |
| --- | --- |
| gridEnergy, gap, gapSum, gapRow | Prove the norm inequality given symmetry and the quadratic form of the grid equation for the vector in question. Sum the congruence gap for an arbitrary list, then specialise to length 56. |
| routeSum, costs, smallImpossible, normalized, dilations | From scalar path sums derive the residue equation. Check the small-degree contradiction and inspect all affine-normalised lists through length four. |
| tripleTest, noTranslate, uniform, mismatch | Check all triples, the separating weights and arithmetic turning pooled counts and shared zero counts into uniform marginals. |
| translates, histogram, once, partitions, allowed6, sixShifts, noAllZero | Verify difference counts, representatives and the six-output restrictions. |
| wordCount, cover123 through coverThree, integrate, reject123 through rejectThree, noOverlap | Run eight pointwise tests by kernel reduction. Prove that an arbitrary list with 56 words and uniform positional marginals cannot fit any of the eight reductions. |
| forcedFifth through rooted | Check capacity arithmetic, sum the inequalities for an arbitrary list of admissible high degrees and low-neighbour counts, and infer the 128 bound and the extremal counts using the cut and degree sum. |
| alternatingExtra, sparePair, cycleBalance, typeSplit | Check the extra-residue relation across adjacent high vertices from the three capacity inequalities, existence of an unused opposite pair, and the count implications. |
| seedSigns through links | Verify the seed, the trade on four shifts, all 3080 squared-row images, the coefficients isolating a seven-cycle, the commutator identity and the links used for generation. |

The grid construction, translation of matrix and route counts to the displayed inputs, affine normalisation argument, derivation of the reduced word cases and admissible degrees, cycle decomposition, Latin sign argument and group generation lemma are written proofs. In particular, the Lean statements Flat, Reduced and admissible specify intermediate inputs. They do not encode the entire host graph.

## Independent checks

The Python program enumerates residual multisets without affine normalisation. It searches candidate output multisets and two sorted lists of shifts, identifying exchange of the two ends but retaining the three possible dilations. It obtains 10, 6, 1 and 1 candidates by overlap and looks for a short covering inequality in either direction. This avoids using the eight hard-coded representatives for the rejection step. It checks the row capacities at equality by integral intervals, builds every oriented grid of the Petersen and Hoffman–Singleton graphs, and tests the 56-symbol example directly. In degree three the displacement congruence includes the correction for a nonzero total, as explained in Section 3. Small graphs validate the counting procedure only.

The script also reads the axiom report for every theorem and permits only propext, Classical.choice and Quot.sound. No external mathematical solver is required.
