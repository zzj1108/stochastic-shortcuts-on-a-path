# Third-order optimal spacing for three stochastic shortcuts

[中文论文](papers/ThirdOrder_ZH.pdf) · [English manuscript](papers/ThirdOrder_EN.pdf) · [Series card](../papers/27.md) · [Lean package](ThirdOrder_Lean4.zip)

**Zijia Zhang · Paper XXVII · 17 December 2026**

令 $\rho$ 表示从三条随机捷径的六个端点中选四个时，最大的最小相邻间距。对于每个全局最优布局，当 $p\downarrow0$ 时，

$$
\rho=Vp+\lambda p^2+\mu p^3+o(p^3),
$$

$$
V=\frac{11\sqrt2-12}{7},\quad\lambda=\frac{9852-9276\sqrt2}{2058},\quad
\mu=\frac{1417292}{50421}-\frac{518849\sqrt2}{33614}\approx6.28006309.
$$

三次项为正，因此第 26 篇二阶边界处的等号可以判定。对任意固定的 $c$，当 $p>0$ 充分小时，所有最优布局的 $\rho$ 都严格大于 $Vp+cp^2$ 当且仅当 $c\le\lambda$。

Subtracting two stationary equations gives an exact polynomial quotient and proves the third-order limit without assuming cubic series for the individual endpoints. At the finer threshold $Vp+\lambda p^2+cp^3$, strict separation is guaranteed for fixed $c<\mu$ and fails for fixed $c>\mu$. The case $c=\mu$ is left open.

## Verification / 复现

Lean 4.19.0 · 140 modules · 279 axiom reports. [Polynomial quotient](Coefficient27.lean) and [spacing theorem](ThirdMain.lean) are the two new modules. A separate symbolic calculation checks the derivative difference from the ordered cost.

From this directory use Lean and Mathlib v4.19.0, Python 3.11+ and SymPy 1.14.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 checks/audit.py
```

[Proof entry point](ThirdMain.lean) · [Build log](build-log.txt) · [Independent audit](checks/audit.txt). Typeset the two manuscripts with Typst 0.15.2 from `papers/en.typ` and `papers/zh.typ`.

Zijia Zhang initiated and directed this work. ChatGPT assisted with formulation, derivations, Lean formalization, computation and writing. Working manuscript without peer review or a priority claim. 研究工作稿，未经同行评审。
