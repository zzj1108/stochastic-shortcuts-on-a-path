[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/198.md)

# 199　四圈与六圈混合时的九点匹配

**A nine-vertex constraint for mixed four- and six-cycles**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

在半长 3+3+2 的情形，取一个与四圈混合的六圈方向 U。选参与数为三的四圈方向 V。U 中选择 V 的九点称为标记点。另一六圈由第 198 篇有唯一方向 W 与 U 对应。

U 的三格之间有 27 对跨格标记点。经 V 的两个中间行各覆盖九对。记标记点间直接边数为 m，经 U 和 W 的两步对数为 p 和 q。每对至多用一次，故 m+p+q≤9。每个 W 格中七个根对标记点有九次命中，至少产生两对，所以 q≥6。

U 中 21 个闭邻域各选三点，总标记命中数为 27。由每个邻域的命中数至多为一加命中对数，得 2m+p≥6，因为直接边被两端各计一次。这迫使 m=3、p=0、q=6。

因此三条直接边互不相交，每个 W 格恰有两根命中两点，五根命中一点。这个分布是混合的必要条件。

## English

In the partition 3+3+2 let U be a six-cycle orientation mixing with the four-cycle. Choose the four-cycle orientation V with participation three. Mark the nine vertices of U choosing V. By Paper 198 a unique orientation W of the other six-cycle aligns with U.

There are 27 cross-cell marked pairs in U. Each of the two intermediate rows of V accounts for nine. Write m for direct marked edges and p,q for pairs routed via U,W. Uniqueness gives m+p+q≤9. Each cell of W has seven roots with nine marked hits, contributing at least two pairs, so q≥6.

The 21 closed neighborhoods within U have 27 marked hits in total. The hits per neighborhood are at most one plus the number of hit pairs. Thus 2m+p≥6 as each direct edge occurs at both ends. This forces m=3,p=0,q=6.

The three direct edges are disjoint. Each W cell has two roots hitting two marks and five hitting one. These are necessary conditions for mixing.

## 形式化范围 · Formal scope

Lean 从配对预算推出唯一三元组，并核验单格命中分布。计数输入由正文给出。 | Lean forces the unique triple and per-cell distribution from the counting inequalities justified in the text.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `11c95a55a866a006c46122c43669fc06aa8fc3949d0989deaa6b2b5abb429864`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
