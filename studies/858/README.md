# Study 858 · 换基边后的置换平方与重复上界

[中文](ZH.md) · [中文 PDF](ZH.pdf) · [English](EN.md) · [English PDF](EN.pdf) · [Lean](P858.lean) · [Build](build.log) · [Tests](check.log) · [Page hashes](visual.log) · [Archive](proof.zip)

Zijia Zhang · 2026-12-30 · AI-assisted working paper, not peer reviewed.

## 主要结果

假设存在参数 (3250,57,0,1) 的简单强正则图。P 按顶点集计彼得森副本。原基边 za 的重复数 E(za) 把同一起点每个第一步超出一次的使用次数相加。换到 iz 后，列间的行置换 Qaj 的平方决定目标。反向读取对应另一条基边 zj。固定 z 时两种计数对 57 个方向的总和相等。

- **原网格**每个起点的重复量至多 53，每条基边至多 166,208。正文式 (5) 按平方像的重数再扣减。
- **换基后的辅助图** G(i,z) 去掉孤立点和单边分量后余 m(i,z) 点。若 m ≤ 144 且没有三角形，重新分组的重复量至多 1,562。不可将该值直接代入某条原基边。
- 令 Wz 为 i 遍历 z 的邻点时 max(m(i,z)−144,0) 的和，W 为所有 Wz 的和。则 **2340P + 63W ≥ 3,334,500** 且 **130P + W ≥ 55,250**。无副本时，每个 Wz 至少为 17。尚未证明所需的 W 上界。

## Proof boundary

Read [Study 857, Sections 1–6](../857/EN.md) for the original route count. The graphs G and D of the present paper differ. D retains crossed matches alone and G additionally requires the square equation. Only G measures actual repetitions. The proof of the numerical bounds is conditional on the indicated input identifications.

| Lean declarations in S858 | Checked implication |
| --- | --- |
| Panel.changeBase, orient, proper, onePerTarget, onePerRow, slotInjective, embedding | With inverse, identity, derangement and Latin laws, verify the coordinate equations, reversal and uniqueness. A separate common-neighbour hypothesis Sparse gives the embedding into crossed edges. |
| Bundle.rowUnique, noSquare, noSidePath | Crossed edges have at most one neighbour per row and at most one common neighbour for distinct flags. Distinct flags in the same row have none. |
| Bundle.tenDistinct, inducedPetersen, mirror, twoOrders | In the graph augmented by row labels and a hub, an indexed crossed triangle induces the ten-vertex graph pet. The two orders are distinct and exhaustive for the same three fixed pairs. The two-subset labels defining pet are given in Section 8. |
| adjusted, edgeCap, allEdges | Given the slot balance, one-slot restriction and support bound in Start, bound excess including the multiplicity deduction. |
| Active.pair, localMoment, moment, heavy, boundary, frameBound | For a finite list without duplicates and a symmetric binary subgraph of crossed edges, prove the two-step estimates and the bound for m ≤ 160. Supply ordinary row and high-row counts, their grouping identities, the excess identity and the ordered triangle count. |
| regroup, jointStar, Frame.star | Given row and column totals of the same contribution table, the previous edge inequality, the internal and external incidence bounds and the directional estimates, derive the vertex inequality. |
| global, roundedGlobal, localConcentrated, spread | With 3,250 vertex records, ten internal incidences and at most 540 external incidences per copy, prove the global inequalities and their stated local consequences under the corresponding hypotheses. |

Paper arguments still identify the actual host grid and paths with the interfaces, derive support and deletion facts, group the row statistics, recover triangles from copies, and count incidences. The per-edge lower bound from Study 857 is also an explicit input. There is no end-to-end Lean theorem from the four host parameters alone. No unconditional positive lower bound for P is claimed.

## Reproduction

From the repository directory for this study check the archive with `sha256sum -c proof.zip.sha256`. Extract it into an empty directory. In that directory run

```sh
sh replay.sh
PAGES=1 sh replay.sh
```

The first command checks [SHA256SUMS](SHA256SUMS), compiles the source in a fresh directory and compares both text logs byte for byte. Use Lean 4.19.0 for Linux x86_64 (6caaee842e94), Python 3.12, a POSIX shell and sha256sum. No Mathlib or network access is needed. [check.py](check.py) checks all 85 axiom reports against propext, Classical.choice and Quot.sound. It also tests the two enumeration methods, every oriented grid of the Petersen and Hoffman–Singleton graphs, the external triangle count, a synthetic non-Moore example and the numerical boundary.

The second command additionally rebuilds both PDFs and compares 40 SHA-256 digests of the RGB pages at 144 dpi. It uses PyMuPDF 1.26.6, fonttools 4.61.1, the bundled Chinese font and DejaVu Sans, Sans Bold and Sans Mono. Set DEJAVU to the font directory if needed. Changes in fonts or rendering versions can change these digests.

## 复核范围

先校验压缩包再解压，运行上面的命令。Lean 覆盖交叉三角形到十点诱导图的方向，以及给定三行点对后的两种次序。从原图提取网格、路径与计数接口的对应、由副本反推三角形和关联总数等仍有正文证明步骤。两个真实小图的 G 都为空，非零重复另由非摩尔图的人工匹配测试。具体数据与式 (13) 的整数核查见 [check.log](check.log)。
