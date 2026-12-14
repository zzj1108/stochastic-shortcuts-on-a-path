# 两条随机捷径的端点谱、相邻间距与三条捷径的七点模型

**Zijia Zhang** · Research manuscript III with extensions · 2026-12-14

[中文论文](papers/Endpoint_Verified_ZH.pdf) · [English manuscript](papers/Endpoint_Verified_EN.pdf) · [Lean index](EndpointMain.lean) · [Lean log](build-log.txt) · [Data](checks/levels.csv)

这是供研究者复核的中英文工作稿。作者发起研究，ChatGPT 参与推导、写作、代码和核验。未经过同行评审，未独立确认文献优先性。

## 如何阅读

路径有 $n$ 个顶点，各条预设捷径独立以概率 $p$ 开通。旅客在开通状态已知后选择最短路。目标是最小化无序顶点对的期望总距离。正文中的两条捷径模型使用 $W_n=n^2p_n$、$K=28+20\sqrt 2$ 和 $\lambda=3+2\sqrt2$。$p_n$ 是初始最优收益组合第一次被追平且随后被严格超过的概率。

- **A 至 C，论文第 1 至 9 页。** 给出全部有限极限、零密度、固定阈值和移动阈值的计数律。
- **D，第 10 页。** 若 $J$ 是正整数且 $n>C_0J$，则从一次 $W_n\le KJ$ 的命中到下一次的间距在 $n/(252J)$ 与 $252n/J$ 之间。上界的存在性适用于任意足够大的起点。$C_0$ 取 100 倍的 `Ends.bound`，常数未优化。
- **E，第 11 页。** 在 $J=1$ 时，超过截断点后全部命中由两条递推序列严格交替给出。两种相邻比值的极限为 $(9+4\sqrt2)/7$ 和 $(11+6\sqrt2)/7$。初始递推项只用来生成序列。
- **F，第 12 页。** 换成三条捷径，在七点图上得到两个全局切换点。另有两个从未全局最优的布局在两两比较中发生两次反超。七点结论没有推广到任意路径长度。

## Verification map

The project is standalone apart from Lean, Mathlib and its pinned dependencies. It builds on the [prior exponent project](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/5f58ef920025785e4fd9e7fd3667b4c77359cfca/spectrum). No checkout of that project is required.

| Result | Lean source | Statements to inspect |
| --- | --- | --- |
| Graph distances, attainable profiles and first global switch | [Shortcuts](Shortcuts.lean), [FastThreshold](FastThreshold.lean), [RealEnvelope](RealEnvelope.lean) | `insertExact`, `FirstCertificate`, `real_transition`, `threshold_unique` |
| Integer classification in both directions | [Equivalence](Equivalence.lean), [Window](Window.lean) | `forward`, `backward`, `close_fwd`, `close_back`, `Close.err` |
| A, all subsequential limits and lower endpoint | [Conclusions](Conclusions.lean), [LimitSet](LimitSet.lean) | `theoremA`, `liminf_exact`, `first_gap` |
| A, infinity and natural density zero | [Density](Density.lean), [Packing](Packing.lean), [Reciprocal](Reciprocal.lean) | `unbounded_levels`, `density`, `Sieve.scarcity`, `Sieve.unbounded` |
| Reduction, counting and uniqueness | [Reduced](Reduced.lean), [Tickets](Tickets.lean), [PellCount](PellCount.lean) | `EndPell.reduce`, `EndPell.unique`, `Ticket.capture`, `Ticket.inject`, `Ticket.count` |
| B and C, exact multiplicities | [Coefficients](Coefficients.lean) | `reduced_level`, `coeff`, `rim_counts` |
| B, fixed threshold and uniform estimate (11)–(12) | [FixedLaw](FixedLaw.lean) | `fixed`, `uniform` |
| C, moving thresholds (15) and examples | [Mobile](Mobile.lean), [FirstLevel](FirstLevel.lean) | `moving`, `jump`, `square_example` |
| D, gap bounds (17) | [Separation](Separation.lean), [Covering](Covering.lean), [Spacing](Spacing.lean) | `separated`, `largeCover`, `covered`, `gap_law` |
| E, exact order and ratios (18)–(19) | [Alternation](Alternation.lean), [Ratios](Ratios.lean) | `first_orbits`, `interlace`, `alternate`, `starts`, `recurrence`, `two_ratios` |
| F, three-chord example (20) | [TripleGraph](TripleGraph.lean), [TripleLaw](TripleLaw.lean) | `Triple.tripleShortest`, `frontier`, `by_states`, `crossing`, `attained`, `optimum`, `reentry` |

The namespace for the endpoint results is `Ends`. In A, `W` uses the graph-defined transition beyond a finite cutoff. In B–E, `visitsAt` requires a certified switch and excludes sizes where it is undefined. The Lean error bounds in B and C multiply the count by the positive number `rate`, which is $\log\lambda$. In C, `d = true` denotes the lower threshold and `d = false` denotes the upper threshold. The term `duration` is $\max(0,\log X+\log\epsilon)$. For F, an unordered layout is represented canonically by increasing edge indices. The three optimal profiles need not have unique realizing layouts.

### 形式化覆盖边界

定理 A 至 F 的陈述均有机器证明。具体证明路线与正文有差别。

1. 式 (8) 的完整二阶余项仍为书面推导。Lean 使用直接的双侧界 $h\le n|W_n-Kh|\le600h$、误差小于 1 及严格方向判定。它们足以证明本文标明的定理。
2. 式 (10) 的一般素因子乘积公式仍为书面证明。机器直接按约化解计数，并证明与所需系数的等价性。零密度证明独立于该乘积公式，详见下节。
3. 式 (13) 的格点面积估计和 (14) 的增长窗口等价式仍为书面证明。定理 B 中的一致界 (12) 使用约化解数量的线性上界，Lean 在 `cat_bound` 里直接证明该界。
4. 第 9 页六个有限案例的独立数值核对由 Python 完成。定理 F 在 Lean 内直接由有限图计算。另有独立的 Python 广度优先搜索供交叉检查。

The full expansion (8), the general factor formula (10), the area asymptotics (13) and the resulting equivalent (14) remain written arguments. The Lean proofs use explicit inequalities, reduced seeds and a linear upper bound on the catalog. Verification checks the specified model and the declarations in this project. It does not establish publication priority.

### 零密度的另一条证明

若素数 $p\equiv3,5\pmod8$ 整除 $z^2-2w^2$，则 2 模 $p$ 是非平方，故 $p$ 同时整除 $z,w$，于是 $p^2$ 整除范数。称这些素数为惰性素数。

惰性素数的倒数和发散。若其收敛，先取有限集合外的尾和小于 $1/8$，令 $m$ 为该有限集合的素数乘积。等差数列 $a+bi=1+2m^2+8mi$ 的每一项模八为三，且与 $8m$ 互素，必有集合外的惰性素因子。令 $D=a+b$。在前 $N$ 项中，每个 $p\le N$ 至多覆盖 $2N/p$ 项。对于 $p>N$，至多覆盖 $DN/p$ 项，因为各项互异且至多 $DN$。取 $N$ 使后者所用素数的倒数和小于 $1/(4D)$，两部分合计覆盖不到一半，矛盾。

设 $A\subseteq[1,N]$ 是一组正整数，且对每个上述素数均有 $p\mid a\Rightarrow p^2\mid a$。假设 $|A|\ge\delta N$，取有限多个 $p>2/\delta$ 使倒数和大于 $4/\delta$。当 $N$ 足够大，取其平方乘积的倍数 $M\in(N,2N]$。对每个 $p$，把满足 $p\nmid a$ 的 $a\in A$ 映到 $pa\bmod M$。每个余数至多有 $p$ 个原像，故像集至少含 $\delta N/(2p)$ 项。不同 $p$ 的像集不交，因为在相应素数下，一个像被 $p$ 整除却不能被 $p^2$ 整除，其他像不可能具有这一性质。求和后超过 $M$，矛盾。最后把每个可出现的正整数 $h\le H$ 映到一个可表示的 $8h\pm1\le9H$，此映射单射，得到所需结论。

## Reproduction

Use Lean 4.19.0, Python 3.9 or later and the supplied Lake manifest. The Mathlib revision is `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Run these commands from the extracted directory. A first build requires access to the declared dependencies.

~~~sh
lake exe cache get
lake env python3 verify.py --jobs 3 --build-dir .proof-build
python3 checks/check.py
python3 checks/levels.py
python3 checks/returns.py
~~~

Use a new build directory to reproduce a clean check. Omitting `--build-dir` also starts in a fresh temporary directory. The verifier rebuilds the entire local import graph, checks the Lean version, rejects warnings and proof placeholders, and audits every requested axiom report. The included build used a preinstalled Mathlib cache with the indicated revision. There are 104 local modules and 141 dependency reports. The only permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The 141 reports cover 141 distinct declarations, including supporting lemmas.

For the Python comparisons, keep assertions enabled. Compare output with [expected.txt](checks/expected.txt), [levels.csv](checks/levels.csv) and [returns.txt](checks/returns.txt). The graph check on seven vertices independently evaluates 455 layouts by breadth-first search. The recurrence check uses exact integers for 100 steps. The first 1,000 levels compare the two norm counts with the product formula.

The two PDF sources start at [zh.typ](papers/zh.typ) and [en.typ](papers/en.typ). Typst 0.15.2, Libertinus Serif and Noto CJK fonts were used. The figures are included. They can be regenerated with `python3 checks/figures.py` and `python3 checks/plots.py`.

~~~sh
typst compile papers/zh.typ papers/Endpoint_Verified_ZH.pdf
typst compile papers/en.typ papers/Endpoint_Verified_EN.pdf
~~~

The checksum file covers the included sources, manuscripts, check outputs and build log. On Linux run `sha256sum -c SHA256SUMS` in this directory.
