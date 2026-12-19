[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/187.md)

# 188　两种补全之间的唯一有理正交变换

**The unique rational isometry between completions**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

设固定外部图有两种不同补全。按第 169–179 篇，记点行矩阵为 B，平面行矩阵为 C，平面与点的关联矩阵为 R。每行每列有 57 个一。两个不同平面交于八点，所以 RRᵀ=49I+8J。这里 J 随矩阵尺寸变化。

一条线在平面内贡献八点，否则贡献一点，故 RB=7C+J。取 H=8R−J，利用 B 的列和为八得到 HB=56C。展开 HHᵀ 时，J 的系数是 512−912+400=0，故 Q=H/56 正交。B 行满秩，因此满足 QB=C 的线性变换唯一。

这个变换固定常向量。H 的条目只有 7 和 −1，后者实际出现，故共同分母恰为 56。在坐标和为零的子空间，Q 简化为 R/7。

## English

Suppose a fixed exterior has two distinct completions. Use the point rows B, plane rows C and plane versus point incidence R from Papers 169–179. R has row and column sums 57. Two distinct planes meet in eight points, so RRᵀ=49I+8J. Sizes of all-ones matrices J follow context.

A line contributes eight points in a containing plane and one otherwise. Hence RB=7C+J. Set H=8R−J. Column sums of B are eight, giving HB=56C. The J coefficient in HHᵀ is 512−912+400=0. Thus Q=H/56 is orthogonal. Full row rank of B makes the map taking B to C unique.

The constant vector is fixed. Entries of H are 7 or −1 and the latter occur, so the common denominator is exactly 56. On zero-sum vectors Q reduces to R/7.

## 形式化范围 · Formal scope

Lean 核验关联变换、正交乘积条目和最小分母的整除条件。几何输入与满秩论证见正文。 | Lean checks transfer, Gram entries and denominator divisibility. Incidence inputs and the rank argument are supplied in the text.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `dcf86c305a2913c22ec82c5304607bc6dbbd5bdc0b2f5f8296511f8e70c6ef5e`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
