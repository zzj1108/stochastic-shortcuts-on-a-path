# Paper XII · 三条随机捷径的精确共端点结构与二阶渐近展开

**Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts**  
Zijia Zhang · 14 December 2026 · Working manuscript

[中文 PDF](papers/Joint_ZH.pdf) · [English PDF](papers/Joint_EN.pdf) · [完整下载 / Complete ZIP](Joint_Lean4.zip) · [Lean 主文件](JointMain.lean) · [Build log](build-log.txt) · [Independent audit](checks/audit.txt)

## 主要结论

在单位区间上放置三条可重复的双向免费捷径，每条以相同概率 $p$ 独立开通，目标是最小化两个独立均匀随机点的期望最短距离。[第十一篇](../profile/) 得到了一阶排列和单侧聚集界。本篇证明了精确重合、唯一性及二阶展开。

![按长度排序后的标准布局。图中放大了间距及不对称性。Canonical configuration with exaggerated separation and asymmetry.](papers/shared.svg)

对每个 $0<p\le 10^{-16}$ 有以下结论。

- **精确共端点。** 每个全局最优布局都能通过左右反射与调整标签写成 $(a,x),(a,y),(a,z)$，其中 $0<a<x<y<z<1$。
- **唯一性。** 这样的标准坐标组恰有一个。论文第 7 节的四个方程在第 8 节指定的区域内唯一确定它。
- **排除回归。** 固定这个最优布局，若改成任意其他概率 $0<q\le1$，则它的成本严格大于该概率下的最小成本。第二个概率可以超出上述低概率区间。

这里的 $10^{-16}$ 是证明给出的充分界。更大的两个概率之间能否出现全局回归，以及有限路径图上的精确分类，本篇均未解决。

## Results

Consider three labelled, independent, bidirectional shortcuts of zero traversal cost on the unit interval. Repeated and degenerate chords are allowed. We minimize expected distance for two independent uniform points. For $0<p\le 10^{-16}$ every globally minimizing triple belongs to one orbit under reflection and relabelling. Its canonical form is the shared-endpoint layout shown above. It is strictly suboptimal at any other positive availability up to and including one. The proof gives a sufficient probability range. It does not locate a phase transition or address all larger probabilities.

Let $A=(\sqrt2-1)/2$, $B=1-A$ and $V=(11\sqrt2-12)/7$. As $p\to0^+$, each coordinate equals its first-order prediction plus the listed coefficient times $p^2$ and a remainder $o(p^2)$.

| 坐标 / Point | 一阶预测 / First order | 二阶系数 / Coefficient | Decimal |
| --- | --- | --- | ---: |
| $a$ | $A$ | $(1732-1261\sqrt2)/294$ | −0.17456905 |
| $x$ | $B-Vp$ | $(8787\sqrt2-11920)/2058$ | +0.24620728 |
| $y$ | $B$ | $(13233\sqrt2-18748)/2058$ | −0.01638092 |
| $z$ | $B+Vp$ | $(3957\sqrt2-8896)/2058$ | −1.60347762 |

![Signed second-order corrections on a common scale](papers/drift.svg)

The leading gaps coincide. The next term breaks the tie.

$$
\lim_{p\to0^+}\frac{(z-y)-(y-x)}{p^2}=
\frac{16680-13722\sqrt2}{2058}\approx-1.32450850.
$$

Thus $z-y<y-x$ for all sufficiently small positive probabilities. This last statement is asymptotic and has no explicit cutoff here.

## 证明索引 · Lean proof map

The 32 inherited Lean sources match Paper XI byte for byte. The 18 additional modules are listed below. All named declarations are in `LimitPath`.

| 论证 / Argument | Sources | Declarations |
| --- | --- | --- |
| 双边误差变化 / Variation of the pair remainder | [Moves](Moves.lean), [Bands12](Bands12.lean), [Variation](Variation.lean) | `pair_slide` |
| 期望成本比较 / Local change of the total remainder | [SingleMove](SingleMove.lean), [EnergyMove](EnergyMove.lean) | `energy_slide`, `compare_excess` |
| 精确共端点 / Projection to a common endpoint | [AxisMove](AxisMove.lean), [Projection](Projection.lean) | `err_move`, `exact_hub` |
| 最短路与成本多项式 / Route identity and cubic cost | [Chain](Chain.lean), [StarCost](StarCost.lean) | `join_line`, `closed_form` |
| 镜像与重标号 / Symmetry reduction | [Orbit](Orbit.lean), [Normalize](Normalize.lean) | `normalize_triple` |
| 一阶条件与排除回归 / Stationarity and no return | [Gradient](Gradient.lean), [NoReturn](NoReturn.lean) | `stationary`, `probability_unique`, `strict_loss` |
| 唯一性 / Uniqueness of the critical tuple | [Uniqueness](Uniqueness.lean) | `unique_critical` |
| 二阶极限 / Second-order limits | [Linearize](Linearize.lean), [Coefficients12](Coefficients12.lean), [QuadraticLimit](QuadraticLimit.lean) | `second_identity`, `coeff_exact`, `second_limits` |
| 完整分类与间距差 / Classification and gap asymmetry | [JointMain](JointMain.lean) | `classify`, `gap_limit` |

## 复核 · Reproduction

安装 Elan 和 Python 3.11 或更新版本。在解压后的 `joint` 目录执行以下命令。首次使用需下载 Lean 与 Mathlib 依赖。形式化核验覆盖 Lean 声明，Python 复算和文字稿另行检查。

Install Elan and Python 3.11+ and run from this directory. The external Lean 4.19.0 toolchain and Mathlib v4.19.0 dependencies are fetched separately.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2
```

The [verifier](verify.py) builds the local dependency closure of `JointMain` and rejects warnings, placeholders and nonstandard dependencies in the requested axiom reports. The archived log records 50 modules and 105 reports, including 28 new reports. Only `propext`, `Classical.choice` and `Quot.sound` occur.

### 复算与排版 · Numerical checks and typesetting

```sh
python3 -B checks/audit.py > reproduced.txt
diff checks/audit.txt reproduced.txt
python3 checks/figures.py
typst compile papers/zh.typ papers/Joint_ZH.pdf
typst compile papers/en.typ papers/Joint_EN.pdf
```

The [audit](checks/audit.py) uses the standard library. It compares the polynomial with [rational polygon integration](checks/integration.py) in 378 cases. It also solves for stationary points at seven probabilities using 155-digit decimal arithmetic, finite differences and Newton iteration. The largest probabilities are exploratory. The computations do not certify optimality. The [Typst sources](papers/main.typ) use Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans.

Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、数值计算、制图及双语写作。本文为未经同行评审的工作稿，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT contributed to problem formulation, derivations, proofs, formalization, computation, illustrations and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
