[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/189.md)

# 190　可整数传输向量的最小质量及取等分类

**Minimum mass and equality in the transport lattice**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

取第 189 篇格 M 中非零向量，正部与负部的质量均为 t。固定正点 p。每个负单位覆盖过 p 的八个平面。若 t≤6，至少有一个平面只见正质量，且其和介于一与六，矛盾。因此 t≥7。

若 t=7，七个负单位所覆盖的平面至多有 55 个，因为任意两个负单位与 p 共面，重复单位也算。至少两个平面含全部正质量，它们的交线容纳正部。同理负部也共线。若一侧为单点，其权为七，另一侧若有多点，可取一个只截其支撑线于一个有权点的平面，违反整除性。

两侧均有多点时，两条支撑线不可能异面，否则过正线和一个负点的平面产生非七倍数。若支撑线重合，横截一个有权点也矛盾。交点必须无权，否则取过交点且不含两线中任何一条的平面。对两线上任意非交点各取一点，存在过这两点而不同于两线共面的平面，故两处绝对权相等。于是各七点全为单位权。

因此极小向量恰为七倍点差或相交线的关联列差。两类分别由 7L 包含关系及第 189 篇的列差判据实现。

## English

For a nonzero vector of M in Paper 189 let t be the common positive and negative mass. Fix a positive point p. Each negative unit covers eight planes through p. If t≤6 some plane has sum strictly between zero and seven, impossible. Thus t≥7.

At seven, the negative units cover at most 55 planes since any two units are coplanar with p, even allowing repetition. Two uncovered planes each contain the entire positive support, which therefore lies on their intersection line. Likewise for the negative support. If one side is a singleton of weight seven, a plane cutting a nonsingleton opposite line at one occupied point contradicts divisibility.

With both sides nonsingleton, skew supporting lines fail by taking a plane through the positive line and one negative point. Coincident lines fail by a transverse cut. Their intersection has zero weight by a plane through it containing neither line. For any two off-intersection positions on opposite lines take a plane through them distinct from the plane of both lines. Their absolute weights must agree. Hence all seven positions on each side have weight one.

The minimizers are exactly seven times point differences and differences of intersecting line columns. Both are attained by Paper 189.

## 形式化范围 · Formal scope

Lean 核验覆盖数界、未覆盖平面的整除推论及横截权相等。空间中的平面选取与分类衔接为书面证明。 | Lean checks coverage bounds, uncovered sums and transverse equality. Plane choices and the geometric classification are written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `65485c082acddc0578c2db4e040585cc8f32a8f4c09d64f25ce31f7db67d99e7`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
