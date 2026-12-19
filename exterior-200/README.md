[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/199.md)

# 200　混合方向迫使二十一圈与七步周期

**A forced 21-cycle and a seven-step pattern under mixing**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

沿用第 199 篇。U 内部是三个七点格之间的匹配所成的二正则图。沿任一圈行号每三步重复，故圈长被三整除。记标记为 1，未标记为 0。由 p=0，每个点至多有一个标记邻点。九个标记点给出十八次邻接命中，其中六次落在标记点，故十二个未标记点各恰好命中一次。

于是零段都长二，标记段长一或二。三个双标记段与三个单标记段分别给出块 1100 和 100。任意两格间若双标记边有 e 条，则双零边有 1+e 条。每格四个零点各有一个零邻点，故与该格关联的两个 e 之和为二。三对格的 e 都为一，每格恰有一个孤立标记。

任一圈的长度为 4d+3s，其中 d、s 为两种块数，所以 d 是三的倍数。若 d 为零，所有单标记都在同一行，至多一个，违背围长。因此所有顶点组成一个二十一圈。两个连续的 100 块会使孤立标记同行，故六块交替，得到循环词 (1100100)³。

这只是半长 3+3+2 中发生混合时的必要条件。局部连通、其他分拆和全局实现问题仍在，401 取等尚未排除。

## English

Use Paper 199. Inside U the matchings on three cells give a 2-regular graph. Row labels recur every three steps on each cycle. Write 1 for a mark and 0 otherwise. Since p=0 each vertex has at most one marked neighbor. Nine marks supply eighteen hits, six on marks, so each of the twelve zeros has one marked neighbor.

Zero runs have length two. Three double marks and three single marks give blocks 1100 and 100. If two cells share e marked edges they share 1+e zero edges. Each cell has four zeros with one zero neighbor each, so the two incident e values sum to two. All three e values are one. Each cell has one isolated mark.

A cycle has length 4d+3s in terms of its block counts. Thus three divides d. If d vanishes, all isolated marks are in one row, allowing at most one, contrary to girth. Hence one 21-cycle contains all vertices. Consecutive 100 blocks would repeat an isolated mark in a row. The blocks alternate, giving cyclic word (1100100)³.

This is conditional on mixing in 3+3+2. Connected local graphs, other partitions and global realizability remain open. Equality at 401 survives these tests.

## 形式化范围 · Formal scope

Lean 核验格间计数、圈长约束与六块的交替性。图到循环词的转换见正文。 | Lean checks cell counts, cycle constraints and six-block alternation. Passage from graph to word is written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `ad6c50d072891539ff01485062425f4c1c882a0ad6b1d4cd2d8542d166e98e90`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
