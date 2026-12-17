# XXVIII　三条随机捷径的最优布局递推与四阶间距

**A convergent iteration and fourth-order spacing for three stochastic shortcuts**

Zijia Zhang · 2026-12-17 · Stochastic Shortcuts on a Path

[中文论文](papers/Recurrence_ZH.pdf) · [English paper](papers/Recurrence_EN.pdf) · [Lean entry point](RecurrenceMain.lean) · [Build log](build-log.txt) · [Checksums](SHA256SUMS)

## 结果与范围 · Scope

单位区间上有三条可独立开通的免费捷径。对充分小的正开通概率 $p$，按照第 2 节从显式初值出发，每一步解同一个矩阵的线性方程组。调整镜像方向并重排端点后，第 $n$ 步与全局最优解的最大坐标误差至多为 $Rp^2(Kp)^n$，其中 $Kp<1$。从六个端点中选取四个所能达到的最大最小相邻间距，其误差至多为上述界的两倍。

For three independent free shortcuts, the fixed-matrix iteration converges for each sufficiently small positive opening probability. At any fixed step $n$ the approximant is polynomial in $p$, and its error divided by $p^{n+2}$ has a finite limit as $p$ decreases to zero. This provides coefficients to any prescribed finite order. No numerical threshold for the range of global optimality is claimed.

$$
\rho=Vp+\lambda p^2+\mu p^3+\nu p^4+o(p^4),\qquad
\nu=\frac{-238712377+125267168\sqrt{2}}{2470629}\in(-25,-24).
$$

四阶系数为负，解决了第 27 篇的三阶临界等号。四阶阈值恰取 $\nu$ 时的严格比较仍然开放。The fourth coefficient settles the cubic equality from Paper XXVII. The strict comparison at the exact quartic coefficient remains open.

## 形式化证明 · Lean proof map

| Source | Mathematical role |
| --- | --- |
| [Jet28](Jet28.lean) · [Gradient28](Gradient28.lean) | The normalized fixed point and exact relation to the iteration in physical coordinates |
| [Algebra28](Algebra28.lean) · [Prediction28](Prediction28.lean) | Polynomial calculus and a continuous divided difference |
| [General28](General28.lean) | Polynomial iterates, exact factorization and scaled limits at every fixed order |
| [Contraction28](Contraction28.lean) | A uniform geometric bound for normalized coordinates |
| [Expansions28](Expansions28.lean) · [Shift28](Shift28.lean) | Cubic displacement of each endpoint |
| [Quartic28](Quartic28.lean) | Exact fourth-order spacing coefficient and its sign |
| [RecurrenceMain](RecurrenceMain.lean) | Recovery for arbitrary global optimizers and the sharp strict tests |

Lean 4.19.0 and Mathlib v4.19.0. The build covers 150 local modules. Ten new modules were compiled. The other 140 sources are byte-identical to their counterparts in Paper XXVII and reused verified build results. The 308 printed axiom reports include repeats and cover 295 distinct declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The verification script checks the local imports recursively, rejects proof placeholders and checks reported dependencies. The paper explains the derivation. The formal claims are the statements in the Lean files.

## 复现 · Reproduction

解压后进入 `recurrence` 目录。先检查校验和，再安装工具链与依赖。首次运行需要联网获取 Lean 和 Mathlib。若要全量重建，请选择一个新的空构建目录。源文件与构建日志均在包内。

From this directory, with elan, Git and Python 3 available, start with an empty `.proof` directory for a fresh run. Use fewer jobs if memory is limited. The first build downloads dependencies. Compare the resulting `.proof/build-log.txt` with [the archived log](build-log.txt).

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
```

独立复算使用 SymPy 1.14.0 和 mpmath 1.3.0。下列脚本不参与 Lean 证明。The [symbolic audit](checks/audit.py) reconstructs four orders from the ordered objective. The [numerical illustration](checks/numerical.py) compares the iterates with a high-precision stationary point. See [exact output](checks/audit.txt) and [numerical output](checks/numerical.txt).

```sh
python3 -m pip install sympy==1.14.0 mpmath==1.3.0
python3 checks/audit.py
python3 checks/numerical.py
```

PDF sources are in [papers](papers/). Build the two editions with Typst 0.15.2 and fonts Libertinus Serif, Liberation Sans, Noto Serif CJK SC and Noto Sans CJK SC. The plot uses the data in `checks/numerical.txt`.

```sh
typst compile papers/zh.typ Recurrence_ZH.pdf
typst compile papers/en.typ Recurrence_EN.pdf
```

## 署名 · Authorship

Zijia Zhang 发起并指导本研究。ChatGPT 协助数学推导、形式化、数值实验和双语写作。本文是研究工作稿，未经同行评审，不主张优先权。

Zijia Zhang initiated and directed this project. ChatGPT assisted with derivations, formal proofs, computations and bilingual drafting. This working manuscript has not undergone peer review and makes no priority claim.
