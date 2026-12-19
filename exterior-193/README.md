[总目录 · Index](../README.md) · [上一篇 · Previous](../papers/192.md)

# 193　局部谱端点的平方和分解

**A sum of squares at the local spectral endpoint**

Zijia Zhang · 2026-12-19

[中文 PDF](ZH.pdf) · [English PDF](EN.pdf) · [Lean](Main.lean) · [Log](build-log.txt) · [ZIP](Lean.zip)

沿用第 192 篇矩阵。取在每行每列和均为零的实向量 v。将局部矩阵恒等式夹在 v 与其转置之间。每格七个数满足七倍平方和减和的平方等于所有无序对的差平方和。因此
56‖v‖²−〈v,Dv〉−‖Dv‖² = ‖Xᵀv‖² + E，
其中 E 是所有格内无序对的差平方和。

对特征值 λ 的非零向量，左边为 (7−λ)(8+λ)‖v‖²。若 λ=7，向量在每格常值，且 Xᵀv=0。反向也成立，因为 D 的度为七，排除了 −8。具体地，按正交特征基展开，所有项非负，只有七方向允许非零系数。

还有定量结论。若每格和都为零，则 E=7‖v‖²，故特征值必须满足 λ²+λ≤49。这个界只针对满足额外零和条件的特征向量。

## English

Use the matrices of Paper 192. Let v have zero sum on every row and column. Sandwich the local identity with v. Within each cell, seven times the sum of squares minus the square of the sum equals the sum of squared differences over unordered pairs. Hence
56‖v‖²−〈v,Dv〉−‖Dv‖² = ‖Xᵀv‖² + E,
where E sums those within-cell differences squared.

For an eigenvector of eigenvalue λ the left side is (7−λ)(8+λ)‖v‖². At seven, v is constant within cells and Xᵀv=0. The converse follows by orthogonal expansion since degree seven excludes −8 and every other spectral contribution is strictly positive.

If each cell sum vanishes, E=7‖v‖². Such eigenvectors must satisfy λ²+λ≤49. This bound requires the additional cell condition.

## 形式化范围 · Formal scope

Lean 对任意整数列表核验零平方和的逐项消失及端点等式的推论。实谱展开与矩阵推导见正文。 | Lean checks vanishing of integer lists of squares and the endpoint implication. Real spectral expansion and matrix derivation are written.

Lean 4.19.0 · Std · `lean Main.lean` · SHA-256 (Lean.zip) `89146517408ef657193f9bdf16f0eed521883fe3867953cbf66341fd5facb3e2`

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化与双语写作。工作稿未经同行评审。 Directed by Zijia Zhang with ChatGPT assistance in derivation, formalization and writing. Working note, not peer reviewed.
