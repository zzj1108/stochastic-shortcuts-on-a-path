[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/194.md)

# 195　十一阶闭步计数排除 56 点分量

**An eleven-step trace obstruction to components of size 56**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

若第 194 篇中 t=1，则八行各七点。记分量邻接为 B，同行矩阵为 R。每点在其余各行各有一邻点和六个两步终点。后者由六种中间行给出，因无三角形和四边形而互异且不邻接起点。故 B²+B=7I+J−R。

行常值空间上的作用是完全图 K₈ 的邻接。其正交补维数为 48，满足 B²+B=7I。记限制的幂迹为 sᵢ，则 s₀=48，s₁=0，且 sᵢ₊₂=7sᵢ−sᵢ₊₁。于是 s₁₁=−6703536，除以十一余七。

然而无环简单图的十一阶闭步按循环移位成十一元轨道，因为十一是素数，固定步只能是常值步。B 和 K₈ 的十一阶幂迹均被十一整除，差也必须如此，矛盾。故每个分量至少 112 点，至多四个分量。

## English

If t=1 in Paper 194 each row has seven vertices. Write B for component adjacency and R for common row. From a vertex one reaches each other row by one edge and by six two-step paths via the six intermediate rows. Girth at least five makes their endpoints distinct and disjoint from the direct neighbor. Thus B²+B=7I+J−R.

The row-constant space carries adjacency of the complete graph on eight vertices. Its orthogonal complement has dimension 48 and satisfies B²+B=7I. Its power traces satisfy s₀=48, s₁=0 and sᵢ₊₂=7sᵢ−sᵢ₊₁. This gives s₁₁=−6703536, congruent to seven modulo eleven.

In a simple loopless graph, rotation partitions closed walks of prime length eleven into orbits of eleven since a fixed walk would be constant. Both full traces are divisible by eleven, hence so is their difference, a contradiction. Every component has at least 112 vertices and there are at most four.

## 形式化范围 · Formal scope

Lean 对任意整数迹序列从递推推出模十一矛盾。空间分解及旋转轨道计数见正文。 | Lean derives the contradiction for every integral trace sequence satisfying the recurrence. The splitting and orbit argument are written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `612f33cc7280375dea68b37eba1b6f7e5d8a566429b02f4a1817e08b2b5f1de8`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
