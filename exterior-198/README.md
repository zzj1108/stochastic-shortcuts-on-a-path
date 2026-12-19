[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/197.md)

# 198　饱和两步匹配与两个六圈的方向刚性

**Saturated two-step matchings force alignment of six-cycles**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

沿用第 197 篇。设两个圈的半长为 a 和 b，某对方向的参与数 s=b。把第一方向中选择第二方向的点标出，每格有 b 个。任取第一方向的两格，从一个标记点经第二方向的 b 格走两步，恰好到达另一格的全部标记点。

固定第一圈以外且不属于第二圈的一行。该行恰有七个根选择第一方向，因为它们与第一方向的一个固定格逐点匹配。每个根至多看到一个标记点，否则同一对标记点通过两个不同中间点相连。行间匹配却要求这七个根共看到 ab 个标记点，故 ab≤7。

两个六圈若混合，参与数必为三和四。取较小者，得到九不超过七的矛盾。故两个六圈间的方向必由固定双射对应。结合第 197 篇，在半长分拆 3+3+2 中，只有四圈与六圈之间仍可能混合。

## English

Use Paper 197 with half-lengths a,b and a pair of orientations with participation s=b. Mark the b participants per cell in the first orientation. From a marked vertex to another cell of this orientation the b two-step routes through the second orientation exhaust all marked targets there.

Fix a row outside both cycles. Exactly seven roots there choose the first orientation by matching to any one fixed cell of it. Each sees at most one mark, since two marks already have a common neighbor in the second cycle. Row matchings require these roots together to see ab marks, so ab≤7.

For two six-cycles mixing would give counts three and four. Taking the smaller gives nine at most seven, impossible. Thus two six-cycles must align by a fixed bijection. In the partition 3+3+2 only a four-cycle paired with a six-cycle can still mix.

## 形式化范围 · Formal scope

Lean 证明任意长度列表的单次命中界及六圈方向二择一。两步匹配饱和的推导见正文。 | Lean proves the single-hit bound for arbitrary lists and the orientation dichotomy. Saturation of the two-step routes is written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `9c05838c1b655c181de017c91807c859bf4806bedc7a90106dfb1dfc19e622a3`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
