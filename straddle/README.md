# 32　三条随机捷径的概率差异与共端点布局的排除

**When unequal opening probabilities rule out every hub on a path**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXII · 18 December 2026

[中文稿](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/straddle/papers/Straddle_ZH.pdf) · [English paper](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/straddle/papers/Straddle_EN.pdf) · [Lean](StraddleMain.lean) · [Build log](build-log.txt) · [Proof archive](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/straddle/Straddle_Lean4.zip) · [Exact audit](checks/check.py)

## 定理 · Results

三条双向、零通行代价的捷径在单位线段上独立开通。目标是最小化两个独立均匀点之间的平均最短距离。将三条边按标签 0、1、2 写为最低、最高和中间开通概率。共端点布局有一点同时属于三条边的端点集合。

Let $P=0.163550351076339787979308972494$ exactly. Label the three independent zero-cost shortcuts by probabilities $(p,q,r)$ with $p\le r\le q$. Let $t=q-p$ and write $F$ for average distance between two independent uniform points on the unit interval.

- 若 $p\le P\le q$ 且 $t\le 10^{-10}$，则每个共端点布局 $u$ 均满足下式。四个端点可以重新优化。
- When the probabilities bracket $P$ and $t\le 10^{-10}$, the explicit layout $W$ in Section 2 beats every hub, including all choices of endpoints and labels.

$$
F_u(p,q,r)-F_W(p,q,r)\ge 10^{-34}+16\cdot 10^{-6}t.
$$

设 $h\ge 10^{-30}$，$3h\le10^{-10}$。在三者都为 $P-h$ 时，论文中指定的共端点布局 $H$ 比 $W$ 至少好 $h/10000$。保持均值 $P-h$，只要 $3h\le t\le 10^{-10}$，上述排除界便适用。例如取 $h=10^{-12}$ 及 $(P-3h,P,P)$。

At equal probabilities $P-h$, a particular hub $H$ beats $W$ by at least $h/10000$ for $10^{-30}\le h\le 10^{-10}/3$. Keeping the same mean and taking $3h\le t\le10^{-10}$ reverses the ranking against the entire hub class. Neither comparison establishes the global optimality of the named witness. The width is a sufficient bound and may admit improvement.

## 证明与复现 · Proofs and reproduction

The 221 modules in the dependency graph comprise 210 inherited files and 11 new files. The Lean 4.19.0 build produced 440 axiom reports for 427 distinct declarations. The only reported axioms are `propext`, `Classical.choice` and `Quot.sound`. The package includes every project source required for the proofs. It uses results from the earlier hub and crossing analyses and does not import any Paper 31 module.

| Source | Role |
| --- | --- |
| [Price32](Price32.lean) · [Distance32](Distance32.lean) · [Gap32](Gap32.lean) | Exact expansion, uniform remainder, slope bounds and completion of the square |
| [Scores32](Scores32.lean) · [Labels32](Labels32.lean) | State integrals, existence, displacement, permutations and reflections |
| [Numbers32](Numbers32.lean) · [HubData32](HubData32.lean) · [Witness32](Witness32.lean) | Rational tables and their identification with the actual layouts |
| [Anchor32](Anchor32.lean) · [Reverse32](Reverse32.lean) | Enclosure of the best hub, comparison with every hub, equal rates |
| [StraddleMain](StraddleMain.lean) | `straddle`, `fixed_mean`, `attainable` |

With elan and Python 3.10 or later, run these commands from this directory or from the extracted archive. Use a fresh build directory for a clean rebuild.

```sh
sha256sum -c SHA256SUMS
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
python3 -B checks/check.py
```

The Python check integrates the lower envelopes of path lengths over clipped polygons with exact fractions. It independently checks 16 costs and compares the rational examples. The proof of the bound for all layouts is in Lean. Compare the audit with [output.txt](checks/output.txt).

The included Typst sources use the supplied SVG. To rebuild the papers with Typst 0.15.2 and the Noto CJK fonts, run the following commands. The optional figure generator uses ReportLab.

```sh
cd papers
typst compile zh.typ Straddle_ZH.pdf
typst compile en.typ Straddle_EN.pdf
```

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、形式化、计算与双语写作。未经同行评审，不主张优先权。AI-assisted working manuscript without peer review or a priority claim.
