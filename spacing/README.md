# A fourth-order spacing law and its equality case for three stochastic shortcuts

[中文论文](papers/Spacing_ZH.pdf) · [English manuscript](papers/Spacing_EN.pdf) · [Series card](../papers/26.md) · [Lean package](Spacing_Lean4.zip)

**Zijia Zhang · Paper XXVI · 17 December 2026**

令 $\rho$ 为从六个端点中取四个能达到的最大最小相邻间距，$M(p,r)$ 为 $\rho\le r$ 时的最优平均距离，$m(p)$ 为无约束最优值。令 $\tau=2-\sqrt2$、$V=(11\sqrt2-12)/7$、$W=(148-103\sqrt2)/7$。当 $0<p\le10^{-16}$ 和 $0\le t\le1$ 时，

$$
M(p,tVp)-m(p)=\frac W4(1-t)^2p^3-H(t)p^4+R,\quad |R|\le501760064 p^5,
$$

$$
H(t)=V^2(1-t)\left(\tau+\frac{23-5\tau}{28}(1+t)\right).
$$

对于任意固定 $s,b\ge0$ 以及充分小的正 $p$，代价不超过 $m(p)+bp^3$ 的每个布局都满足 $\rho>sp$，当且仅当 $b<\frac W4\max(0,1-s/V)^2$。这也判定了等号。

The negative fourth-order correction resolves the cubic tolerance test below the natural spacing. We prove a uniform fifth-order error bound, a quantitative location theorem for every constrained optimizer away from saturation, and the second-order location of the unrestricted spacing threshold. The probability bound is sufficient and deliberately conservative.

## Verification / 复现

Lean 4.19.0 · 140 modules · 278 axiom reports. Twelve new modules. [Uniform bound](Correction26.lean) · [Equality case](Resolution26.lean) · [Optimal spacing](Boundary26.lean) · [Constrained layout](SpacingMain.lean). Independent eight-state checks verify the trial coefficients.

From this directory use Lean and Mathlib v4.19.0, Python 3.11+ and SymPy 1.14.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 checks/audit.py
```

[Proof entry point](SpacingMain.lean) · [Build log](build-log.txt) · [Independent audit](checks/audit.txt). Typeset the two manuscripts with Typst 0.15.2 from `papers/en.typ` and `papers/zh.typ`.

Zijia Zhang initiated and directed this work. ChatGPT assisted with formulation, derivations, Lean formalization, computation and writing. Working manuscript without peer review or a priority claim. 研究工作稿，未经同行评审。
