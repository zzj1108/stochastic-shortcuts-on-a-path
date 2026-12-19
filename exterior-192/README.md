[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/191.md)

# 192　第二层的横截排列与第三层的矩阵恒等式

**Transversal permutations and a local Gram identity**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

保持第 191 篇的根线 l 和第三层 F。第二层有 2352 点。记 X 为 F 对第二层的邻接矩阵。每列有八个一，每行有 42 个一。每列的八个邻点中没有两个同行或同列，否则它们有公共邻点却距离为三。因此每列给出一个八阶排列，每一格被 294 列选中。

令 R、C、T 分别指示同行、同列、同格，均包含对角。不同且不同行不同列的线互相异面，在整个外部图或相邻或恰有一个公共邻点。公共邻点只能在第二、三层。逐项计数得到
XXᵀ = 49I + J − R − C + T − D − D²。

特别地，对两格不同行不同列的 49 对顶点，共同出现于第二层排列的次数总和，恰为 49 减去格间边数和格间两步路数。每一对实际顶点的次数至多一。

## English

Retain the root l and last layer F of Paper 191. Write X for adjacency from F to the 2352 second-layer vertices. Columns have weight eight and rows weight 42. No two entries selected by a column share a row or column of the grid, since they have a common neighbor. Thus each column selects a permutation of order eight. Each cell occurs 294 times.

Let R, C and T indicate common row, common column and common cell, including diagonals. Lines in distinct rows and columns are skew, hence adjacent or with one common exterior neighbor. That neighbor lies in layer two or three. Entrywise counting gives
XXᵀ = 49I + J − R − C + T − D − D².

For two cells in distinct rows and columns the total co-occurrence count is 49 less the number of cross edges and two-step walks between them. Each actual vertex pair occurs together at most once.

## 形式化范围 · Formal scope

Lean 逐项核验矩阵恒等式及非同行列点对的互斥计数。距离与分层输入见正文。 | Lean checks the entry identity and pair exclusion given the layer counts. The metric inputs are written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `fda9efbab8797e2c1348522e117126c7dcaa34267027cd8f1434f29eb7d01b11`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
