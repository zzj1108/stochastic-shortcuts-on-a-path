[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/188.md)

# 189　点面变换的整性判据与七进分母

**Integral transport and the denominator at seven**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

沿用第 188 篇，令 L 为 400 维整数向量中坐标和为零者。R 与转置都保持 L。在 L 上定义 M 为能经 Q 整数传输的向量。由于 Q=R/7，M 恰由所有平面和均被七整除的向量组成，且包含 7L。

对任意整数外部权重 y，若坐标和为零，则 By 属于 M，因为 QBy=Cy。特别地，任意两条线的点关联列之差都通过全部同余检验。反向传输由转置给出，所以 Q 将 M 双射到对偶的可传输格。

这个限制确实有内容。取两个不同的点，有 49 个平面只含第一点，另有 49 个只含第二点。它们的单位向量差经 Q 后恰有 98 个非零坐标，绝对值都是 1/7，故不在 M。由此 L/M 是非零的七元向量空间。

## English

Use Paper 188 and let L be the integral zero-sum lattice in 400 coordinates. R and its transpose preserve L. Let M consist of vectors in L transported integrally by Q. Since Q=R/7 on L, membership amounts to divisibility of every plane sum by seven. In particular 7L lies in M.

For integral exterior weights y of sum zero, By belongs to M since QBy=Cy. Differences of line columns thus pass every congruence. The transpose gives inverse transport, so Q bijects M onto the corresponding dual lattice of transportable vectors.

For two distinct points, 49 planes contain just the first and another 49 just the second. Their unit difference therefore has 98 nonzero image entries, each of magnitude 1/7. This difference lies outside M. Hence L/M is a nonzero vector space over the field of seven elements.

## 形式化范围 · Formal scope

Lean 对任意指标集证明逐项整除与整数原像等价，并核验单位差障碍。格的几何应用见正文。 | Lean proves the indexed divisibility criterion and the unit obstruction. The lattice application is written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `d3955f1c7152f616693496f7cdc9b60f4b5ec08d730c114c77cbcdc2bfdaea6a`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
