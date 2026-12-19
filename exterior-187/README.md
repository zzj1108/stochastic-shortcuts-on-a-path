[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/186.md)

# 187　外部图的三次谱关系与整数投影

**A cubic relation and integral spectral projectors**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

取一个 400 点独立集，记外部邻接为 A，全一矩阵为 J。第 186 篇的第二层矩阵为 A²−49I，第三层为 J−I−A−(A²−49I)。代入三步递推并整理，得到 (A+I)(A²+A−56I)=42J。以下只在坐标和为零的空间工作。

令 w=(56I−A²−A)v。则 Aw=−w，且 w 在负一特征空间上等于 56v。于是 w/56 是正交投影。余项 z=56v−w 满足 A²z+Az=56z，所以 (A+8I)z 和 (7I−A)z 分别属于 7 和负八特征空间，两者之和为 15z。

这给出整数向量的无除法分解。对整数输入，三个正交分量乘以 840 后均为整数。谱本身已知，本文关注投影的分母。背景见 Dalfó 的摩尔图综述定理 5.5。

## English

Let A be adjacency outside a 400-coclique and J the all-ones matrix. Substitute the second layer A²−49I and the third layer J−I−A−(A²−49I) into the three-step recurrence of Paper 186. Collecting terms gives (A+I)(A²+A−56I)=42J. Work on vectors of sum zero.

Put w=(56I−A²−A)v. Then Aw=−w and w=56v on the minus-one space. Symmetry makes w/56 the orthogonal projection. The remainder z=56v−w satisfies A²z+Az=56z. Thus (A+8I)z and (7I−A)z lie in the 7 and −8 spaces and add to 15z.

For integral input all three components become integral after scaling by 840. The spectrum is known. The point here is an explicit denominator bound. See also C. Dalfó, A survey on the missing Moore graph, Theorem 5.5.

## 形式化范围 · Formal scope

Lean 核验三次递推下三个投影的逐坐标特征方程及重构。矩阵代入与正交性见正文。 | Lean checks the three coordinate eigen-equations and reconstruction from the cubic recurrence. Matrix substitution and orthogonality are written arguments.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `e16fe7e002cde5b15cac99c4992360813481f3cc71f867351a17eff2215a9f0a`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
