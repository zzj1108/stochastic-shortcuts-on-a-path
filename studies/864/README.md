# 864 · 跨基边配对在 9 核中的存活

[论文入口 · Overview](../../papers/864.md) · [中文正文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf)

Zijia Zhang · 2026-12-31 · AI-assisted working paper, not peer reviewed

假设存在参数 (3250,57,0,1) 的简单强正则图。P 按顶点集统计彼得森副本。W 是每张定向辅助图去掉孤立点和单边分量后，点数超过 144 的部分之和。

**2400P + 447W ≥ 6,491,160,000**，故 W≤14,521,610 足以推出 P>0。此处没有证明所需的 W 上界。

即使只有一端幸存，其配对仍排除两个置换方向。第 7–12 节给出从行对分布强制二循环的判据。第 26 节证明，若 P=0 且 W≤14,550,000，在核中出现的不同带根旗数 N 以及两端都在核中的配对数 B 满足 448N+2B≥58,633,191。单凭 B 大并不能推出二循环存在。

## Verification map

[P864.lean](P864.lean) uses Lean 4.19.0 and Std. Its 97 theorem declarations include supporting results from [Study 863](../863/README.md). The table lists representative entry points.

| Sections | Declarations | Mathematical inputs and scope |
| --- | --- | --- |
| 2–6 | Reading.transfer, Sphere.checkRows, Sphere.uniqueMate | Flipped readings on given grids, rooted three-flag patterns and unique pairing under child adjacency and row assumptions. |
| 7–8 | Sphere.recover, Sphere.distinctMates, Sphere.nonarc, Sphere.forceByMates | Direct proofs of local exclusions. The completion test takes a row covered by mate records except for at most one eligible candidate. |
| 9–10 | parityPart, obstruction, barriers | The odd-component count with doubled edges given the incidence data in Part and Barrier. The sum takes Σc=60P. The inequality is proved directly. For the classical criterion see [Tutte (1952)](https://doi.org/10.4153/CJM-1952-028-2). |
| 11–12 | Orbit.rowBill, Orbit.totalBill, survival, orbitCap, supportBound, pairedCount, doubleCap | Per-pair deletion ranks determine the loss. Summation uses a charge assignment, peeling capacities and witness counts. |
| 13–19 | Grid.weightedLayer, weighted, localSquare, firstLayer, boundary, low, smallOrder | Grid moment identities and the scaled integral first layer. Projection and layer sorting are supplied in prose. |
| 20–24 | parameters, simultaneous, certificate, fibre, fromBand, fromTail, scarce, end338, smallPieces, nine, GridBill.estimate | The interval and pair tests run in the kernel. The remaining steps take degree sums, peeling data, charge accounts and grid data. The bound of 2,151 edges applies to the entire 9-core of a qualifying chart. |
| 25–26 | mainCount, thresholds, concentration, joint | Global summation and numerical deductions from the stated incidence, demand, mark reuse and survival relations. |

从原图公理构造上述记录、给出层排序、证明副本重数和实际图上的费用分配仍由正文完成。全局定理有明确输入，尚未实现从原图公理到最终结论的端到端 Lean 证明。

## Independent checks

The [axiom log](build.log) and [test log](check.log) are included. [prices.csv](prices.csv) uses marks in thousandths, quadratic coefficients in tenths and weights in twentieths. A final upper endpoint of zero means no upper bound. One unit of marked charge is represented by 196,000 in Lean.

- Arithmetic checks cover 127,039 critical triples, 36,963 ordered band and load combinations and all 489 middle orders.
- The degree-three and degree-seven Moore graphs have no chart edges in these tests. A separate local configuration exercises the crossed links. The five-row test covers all derangements, all simple supergraphs of their undirected supports and all disjoint S,T, for 497,664 checks.
- Among 120 synthetic paired graph families, 90 have both lost and doubly surviving pairs. These tests check the loss inequality independently of the host construction. They do not model the full degree-57 geometry.

## Reproduction

Download proof.zip and proof.zip.sha256 from the study directory. Use a POSIX shell, sha256sum, Python 3.12.16 and the Linux x86_64 release of Lean 4.19.0, commit 6caaee842e94.

```sh
sha256sum -c proof.zip.sha256
python3 -m zipfile -e proof.zip replay864
cd replay864
sh replay.sh
PAGES=1 sh replay.sh
```

The [replay script](replay.sh) checks [SHA256SUMS](SHA256SUMS), recompiles in an empty temporary directory, runs the [independent arithmetic and graph tests](check.py) and compares the two logs byte for byte. No network or Mathlib is required. The axiom audit allows only propext, Classical.choice and Quot.sound. The last command additionally recreates both PDFs using [render.py](render.py) and compares the RGB digests of 56 pages at 144 dpi with [visual.log](visual.log). This requires PyMuPDF 1.26.6, fonttools 4.61.1, its matching DejaVu Sans, Sans Bold and Sans Mono font files and the Chinese font bundled with PyMuPDF. Set DEJAVU to the font directory if needed. Different builds or fonts may change the digests.
