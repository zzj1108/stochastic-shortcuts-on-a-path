# 863 · 跨基边的核与彼得森副本

[论文入口 · Overview](../../papers/863.md) · [中文正文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf)

Zijia Zhang · 2026-12-31 · AI-assisted working paper, not peer reviewed

假设存在参数 (3250,57,0,1) 的强正则图，P 按顶点集统计彼得森副本。W 沿用[第 862 篇](../862/ZH.md)的定义。每张定向辅助图去掉孤立点与单边分量后，设余下 m 面旗。W 是全部 185,250 张图的 max(m−144,0) 之和。

**120P + 23W ≥ 325,113,750**，因此 W≤14,135,380 可以保证 P>0。若 P=0 且 W≤14,250,000，至少 6,026 张定向辅助图各有一个不少于 311 面旗的 9 核分量。W 的所需上界仍未证明。

## What the verification covers

The working paper assumes a hypothetical strongly regular graph with parameters (3250,57,0,1). [P863.lean](P863.lean) contains 87 theorems, including supporting results carried forward from Study 862. Lean checks local arguments and a conditional global calculation. The host-to-record constructions and their compatibility are proved in prose.

| Sections | Lean declarations | Inputs and conclusions |
| --- | --- | --- |
| 2–3 | Reading.transfer, Reading.oddNeighbourhood, Reading.markProduct | Flips, parity and products on finite lists. The identification of old slots with actual chart flags uses the manuscript. |
| 4–7 | Sphere.checkRows, Sphere.uniqueMate, Sphere.forceFromCharts | The child graph has row matchings and common-neighbour rules. Excluding triangles gives a unique reverse witness for the chart square. Incompatible candidate rows force the three-flag Petersen pattern. These two direct proofs require no precomputed permutation. |
| 4–7 | Around.permitted, Around.forced, Transport.mate, cut, cuts | Permutation versions take the row matching data, exclusions or square test as specified. The counting lemmas take incidence identities. A paired occurrence is in a full chart and need not be in its core. |
| 8–13 | Grid.young, weighted, firstLayer, low, smallOrder, cheaperSmall | Quadratic estimates and small-order bounds under matrix, layer or scalar data. The ordering of flags into the projection layers is a manuscript step. |
| 14–15 | parameters, simultaneous, allOrders, certificate, fibre, fromBand, fromTail, pairLoss | Kernel checks of the rational table, its coverage, the grouped charge and the pair bound. The last band extends to infinity. |
| 16–18 | scarce, end310, smallPieces, nine, deleted, survivor, shifted | Density, size and edge bounds with the stated degree and peeling assumptions. The 1,907 edges belong to the whole core. |
| 19–22 | GridBill.estimate, liftChart, mainCount, thresholds, counts | GridBill takes local payments, loss bounds, products and demand. Chart takes the budget, removed edge costs and stopping data. The final sum uses the incidence, transfer and reuse identities. |

The marked calculations use 196,000 units per unit cost. The [table](prices.csv) gives marks in thousandths, quadratic coefficients in tenths and weights in twentieths. Columns w2 through w54 index positive even masses. In the last row an upper endpoint of zero indicates no upper bound.

[build.log](build.log) records the axiom report for each theorem. [check.log](check.log) gives the independent rational checks, including 33,075 ordered tests and 1,053 middle orders. The degree-three and degree-seven graphs have zero full-chart occurrences in this test. The 400 synthetic examples exercise the permutation rules only. Neither test establishes existence of a host of degree 57.

## 形式化边界

从原图构造各项记录、解释置换与辅助图的对应、分层排序和实际费用分配仍依赖正文。全局求和使用每个副本含 15 条边、每张图作为标号复用 56 次等计数恒等式。尚无从强正则图公理出发的端到端 Lean 证明。两份论文的第 23 节列出剩余问题。

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay863
cd replay863
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 48 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.
