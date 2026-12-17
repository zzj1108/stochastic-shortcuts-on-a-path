# Why the longer shortcut is repeated in optimal three-site layouts

[中文论文](papers/TieBreak_ZH.pdf) · [English manuscript](papers/TieBreak_EN.pdf) · [Series card](../papers/25.md) · [Lean package](TieBreak_Lean4.zip)

**Zijia Zhang · Paper XXV · 17 December 2026**

在单位区间上，三条独立随机捷径至多使用三个位置。对充分小的正开通概率 $p$，每个三点最优布局都重复严格较长的边。允许代价高于三点最优值 $b p^4$ 时，对于固定 $0\le b<\Delta$，结论仍成立。固定 $b>\Delta$ 时，重复短边的显式布局给出反例。

$$
\Delta=\frac{48-23\sqrt 2}{14}V^2\approx0.2852736601,\quad
V=\frac{11\sqrt 2-12}{7},\quad W=\frac{148-103\sqrt2}{7}.
$$

Relative to three copies of the best single shortcut, the three-site minimum has expansion

$$
m_3(p)-E_0^*(p)=-\frac34 W p^3+\frac{15+23\sqrt2}{28}V^2p^4+o(p^4).
$$

The two orientations tie at cubic order. The fourth-order terms select the longer repeated edge and give a sharp tolerance threshold away from equality. The equality case is open here.

## Verification / 复现

Lean 4.19.0 · 133 modules · 268 axiom reports. Seven new modules cover the state expansion, geometric reduction, uniform localization, matching examples and threshold proof. [Quartic limit](Selection25.lean) · [Threshold and optimizers](TieBreakMain.lean). The independent eight-state calculation checks trial coefficients only.

From this directory use Lean and Mathlib v4.19.0, Python 3.11+ and SymPy 1.14.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 checks/audit.py
```

[Proof entry point](TieBreakMain.lean) · [Build log](build-log.txt) · [Independent audit](checks/audit.txt). Typeset the two manuscripts with Typst 0.15.2 from `papers/en.typ` and `papers/zh.typ`.

Zijia Zhang initiated and directed this work. ChatGPT assisted with formulation, derivations, Lean formalization, computation and writing. Working manuscript without peer review or a priority claim. 研究工作稿，未经同行评审。
