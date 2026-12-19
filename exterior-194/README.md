[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/193.md)

# 194　连通分量必须由整格组成

**Components are unions of entire pencil cells**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

在第 191 篇的第三层取一个连通分量 S，令 n 为其大小。向量 v=448·1_S−n·1 在每一行和每一列的和为零，因为匹配保证各行各有 n/8 个成员，各列同理。分量无出边，故 Dv=7v。

第 193 篇的端点等式迫使 v 在每格常值。于是任意一个格要么七点全在 S，要么全部不在。更强的是，对每个第二层顶点 z，若 b 是其在 S 中的邻点数，Xᵀv=0 给出 448b=8n。故存在正整数 t 使 n=56t，每行每列恰有 t 个整格，所有 z 对 S 的邻点数同时为 t。

这个结论把任意局部分裂限制为八阶二部图的正则边划分。每个分量以行和列为两侧，以它占据的格为边。各分量的度数之和为八。

## English

Take a component S in the last layer of Paper 191, of size n. The vector v=448·1_S−n·1 sums to zero on every row and column since each contains n/8 members by matching. No edge leaves S, so Dv=7v.

The endpoint identity of Paper 193 forces v constant on each cell. Thus all seven vertices of an occupied cell belong to S. Moreover, if a second-layer vertex z has b neighbors in S, then Xᵀv=0 gives 448b=8n. Hence n=56t for a positive integer t, every row and column contains t full cells and every z has exactly t neighbors in S.

Any local splitting therefore induces a regular edge partition of the complete bipartite graph on eight rows and eight columns. Each component takes its occupied cells as edges and the degrees sum to eight.

## 形式化范围 · Formal scope

Lean 从端点零差与列和条件推出整格性、统一交数和大小。端点条件的推导依赖第 193 篇。 | Lean derives cell closure, uniform counts and size from the endpoint conditions of Paper 193.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `10c9883fbbdca9c0b8102862cdf06588ebff7fa83e4ed03c106fdee02e8439db`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
