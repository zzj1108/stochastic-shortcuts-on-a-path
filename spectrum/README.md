# 两条随机捷径的临界指数谱与极限分布 · Lean 核验报告

Zijia Zhang · 2026 年 12 月 13 日 · 中英文工作稿配套文件

**结论**　Lean 4.19.0 已编译通过从 `LawMain.lean` 导入的全部 80 个本地模块。108 次公理检查涉及 95 个不同的声明，其中有些声明在所属模块和总入口重复检查。构建记录没有错误或警告。公理依赖只出现 `propext`、`Classical.choice` 和 `Quot.sound`。源码中没有 `sorry`、`admit`、`native_decide` 或自定义公理。

## 1　核验了什么

路径图有 $n$ 个顶点。预先选两条不同的无向捷径，每条连接一对不相邻的顶点，两条捷径允许共用端点。每条捷径独立地以同一概率 $p$ 可用。记两条捷径各自单独开通时的总距离节省之和为 $S$，同时开通时的总距离节省为 $T$。距离对所有无序顶点对求和。由四种开通状态，期望节省为 $p[(1-p)S+pT]$。当 $p>0$ 时，比较布局等价于比较直线 $(1-p)S+pT$。初始布局先最大化 $S$，并列时再最大化 $T$。记竞争布局首次追平初始布局并在此后严格胜过它的临界概率为 $p_n$。

在 `LawMain.lean` 及其导入的 `ShortcutSpectrum.lean` 中可查看主要定理的类型与公理依赖。下表将工作稿的数学结论与 Lean 声明对应起来。

| 结论 | Lean 声明 |
| --- | --- |
| 两条捷径加入后，计算得到的距离确为最短路长度 | `Shortcuts.twoChordShortest` |
| 四种开通状态的期望收益等于 $p$ 乘以收益直线，实际布局在首次切换前全局最优 | `Shortcuts.Spectrum.expected_line`、`Shortcuts.Spectrum.expected_switch` |
| 公式（1）中所有正损失、正增益对手的交点最小值与临界证书定义等价 | `Shortcuts.Spectrum.threshold_iff_minimum` |
| 临界证书保证切换前全局最优、临界点相交、之后严格胜出，且临界概率唯一 | `Shortcuts.Spectrum.real_transition`、`Shortcuts.Spectrum.threshold_unique` |
| 子序列幂律指数恰为 $[1,2]$ | `Shortcuts.Spectrum.spectrum` |
| 对 $1<α<2$ 和任意 $C>0$，存在严格递增的 $n_i$ 使 $n_i^αp_{n_i}→C$ | `Shortcuts.Spectrum.prescribed_limit` |
| $p_{2858}=3/72523$ | `Shortcuts.Spectrum.example_2858` |
| 对任意合法整数偏移，七段候选给出模型的首次切换 | `PathLaw.first_envelope`、`PathLaw.global` |
| 由原图最短路计算的联合收益余项界 | `PathLaw.joint_estimate` |
| 充分大的有限路径存在临界值，且远离分段边界时可用七段函数逼近 | `PathLaw.correct`、`PathLaw.graph_approx`、`PathLaw.graph_tracks` |
| 任意相位起点的区间计数误差 | `PathLaw.zone_discrepancy` |
| 原图上 $np_n$ 的经验分布极限 | `PathLaw.path_law` |
| 小阈值区间的精确分布 | `PathLaw.full_lower_tail` |
| 原子的位置、质量和两重极限 | `PathLaw.jump_identity`、`PathLaw.jump_size`、`PathLaw.limiting_atom` |
| 随路径规模缩小的窗口及两端受限的区间计数 | `PathLaw.shrinking_targets`、`PathLaw.shrinking_band`、`PathLaw.sparse_probability` |

## 2　定理中的量词和边界

**指数谱。** `Occurs α` 的含义是存在固定的 $0<A≤B$，使任意大的规模中都能找到 $n$ 满足 $A≤n^αp_n≤B$。任意指定正极限系数的结论只针对开区间 $1<α<2$。

**有限例子。** 对 $n=2858$，取 $q=(591,2266)$、$u=(591,2265)$、$v=(592,2266)$。布局 $\{q,u\}$ 和 $\{u,v\}$ 的单边收益差为 $6$，联合收益差为 $145040$。交点为 $6/(6+145040)=3/72523$。`Shortcuts.SmallExample.at2858` 还证明任意合法竞争布局在此点的收益不超过初始布局。证明使用 `ExampleMargin` 和 `ExampleTransport` 对其他边的损失和收益变化作统一估计。

**有限前缀。** `Shortcuts.sizeCut` 是存在性证明给出的充分界 $1024(20480000+1)$。对每个达到该界的 $n$，`PathLaw.correct` 证明 `PathLaw.probability n` 满足原图上的 `Threshold`。此辅助函数在界前按约定补零，以便定义在全体自然数上。小规模的实际临界值需由 `Threshold` 判定，例如上面的 $n=2858$。分布和窗口定理允许界前任意赋值，有限项不会影响所给极限。这个存在性界不主张最小性。

**分布。** 记 $a_*=2+2\sqrt2$、$K=10+7\sqrt2$。在任意实数 $y\ne a_*$ 处，沿整数上限 $X$ 有

$$
\lim_{X\to\infty}\frac{1}{X}
\#\{1\le n\le X: n p_n<y\}=F_{<}(y).
$$

这里的 $F_{<}$ 是 `PathLaw.cdf`，由偶数和奇数两组分段函数各以一半权重给出。对 $0\le y\le\sqrt2$，$F_{<}(y)=y/K$。临界点 $a_*$ 处的质量用以下次序解释。

$$
\lim_{\varepsilon\downarrow0}\lim_{X\to\infty}
\frac{\#\{1\le n\le X:a_*-\varepsilon\le np_n<a_*+\varepsilon\}}{X}
=\frac{5-3\sqrt2}{2}\approx0.3786796564.
$$

应先固定窗口并增大规模上限，再让窗口收缩。该式没有断言有这一比例的有限规模恰好取到 $a_*$。经验分布定理在 $y=a_*$ 处不作断言。

**缩小窗口。** 对固定 $1<\alpha<2$ 和 $c>0$，令 $N_c(X)=\#\{1\le n\le X:n^\alpha p_n\le c\}$。工作稿第 10 节的计数公式为

$$
\lim_{X\to\infty}\frac{N_c(X)}{X^{2-\alpha}}
=\frac{c}{(10+7\sqrt2)(2-\alpha)}.
$$

对 $0<a<c$，计数条件换成 $a<n^\alpha p_n\le c$，右端分子相应换成 $c-a$。这两个结论均适用于任意整数上限 $X$ 趋向无穷的情形。

## 3　从图距离到极限的证明步骤

1. `BoundedPair` 从单边二次损失及距离稳定性推出一个与 $n$ 无关的半径，真实初始布局与首先追平它的对手都在其中。
2. `FrameBridge` 以 $1+(2-\sqrt2)(n-1)$ 为展开中心。Lean 的折叠相位 $t$ 是工作稿无扰动距离 $x_0$ 的两倍，取值从 0 到 2。`LayoutBridge` 把七段中的每一对候选还原到合法的有限路径边对。
3. `GainRemainder`、`SoloBridge` 处理奇偶修正并显式估计单边余项。对有相同初始标记的布局，另用精确整数恒等式核验 $S$ 相等。
4. `RouteMin`、`RoutePoint` 把原图上的最短路化为两条单边路线与两种反向连用路线的比较。`Stripe`、`RectTable`、`SumBridge` 估计分区边界的格点数并求和，得到对 $4T-2S$ 的线性误差界。
5. `VolumeBridge`、`ScoreBridge` 把两项收益统一换算到 $np$ 尺度。`CompareBridge`、`TransferBridge` 结合真实首次切换证书、各段候选和所有竞争布局的下界，推出固定远离断点时的逼近。
6. `Rotation` 到 `Folded` 用取整和递推证明均匀分布。`LawMixture` 给出七段模型的分布，`ResultBridge` 把它应用于实际完整路径模型。
7. `RareMass`、`RareBlock`、`RareCount` 控制随规模变化的区间。对每一段，当相位与两端距离超过 $ε$ 且 $100C/n<ε$ 时，$np_n$ 的近似误差小于 $ε$，其中 $C$ 为 `PathLaw.error`。断点邻域的贡献另用区间计数误差控制。
8. `RarePowers`、`RareSum`、`RareLimit` 用分块和相邻端点的幂次差求和，得到按奇偶配对的计数渐近式。`RareAll` 和 `FullLaw` 处理截断、奇偶上限与有限前缀，得到对全部正整数规模的结论。

## 4　复现

使用 Lean 4.19.0、Lake、Git 和 Python 3.9 或以上版本。解压后进入 `PathLawProof` 目录。首次获取固定版本的 Mathlib 和缓存需要联网。下面的第二条命令在临时目录重新编译所有本地证明。Windows 上可按安装情况将 `python3` 换成 `python`。

```sh
lake exe cache get Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics Mathlib.Analysis.SpecialFunctions.Pow.Continuity Mathlib.Tactic.FieldSimp Mathlib.Tactic.Linarith Mathlib.Tactic.Positivity Mathlib.Tactic.NormNum Mathlib.Tactic.Ring Mathlib.Tactic.FunProp Mathlib.Tactic.GCongr Mathlib.Topology.Algebra.Order.Floor
lake env python3 verify.py --jobs 2
```

如需复用本地编译结果，第二条命令末尾可加 `--build-dir fresh`。脚本核对源文件、依赖树、锁文件与 Lean 版本。项目还提供 `SHA256SUMS` 核对归档文件，以及 `build-log.txt` 查看每个模块的检查记录。公理检查次数包含对同一声明的重复检查。只接受 `propext`、`Classical.choice`、`Quot.sound`，并拒绝证明占位符、自定义公理、使用 `native_decide`、编译错误和警告。

若内存有限，可用 `--jobs 1`。首次获取全部依赖的缓存也可以用 `lake exe cache get`。成功时输出应包含以下两行。

```text
Target LawMain
80 modules, 108 axiom reports
```

### 独立数值复核

下列四项已重新运行，输出与 `checks/` 所附记录相符。它们可独立于 Lean 使用。

```sh
python3 -B checks/example.py
python3 -B checks/dilations.py
python3 -B checks/envelope.py
python3 -B checks/routes.py
```

- `example.py` 用广度优先搜索计算两种布局的距离和，并逐一检查 4,079,793 条外部边。脚本算出的最小裕量 70,666,164 是附加数值结果。Lean 以解析不等式证明同一临界概率。
- `dilations.py` 用整数比较确定膨胀乘数，复核第 3 页的示例表。
- `envelope.py` 用精确二次整数运算检查 456,120 条端点不等式。
- `routes.py` 在 753 个小布局上比较两种距离算法，另对每个分段中的一对指定布局作数值抽查。

### 论文与核验边界

`papers/` 含中英文 PDF、可编辑 Typst 源文件和矢量图。可使用 Typst 0.15.2 和 Noto CJK SC 字体运行 `typst compile papers/zh.typ` 与 `typst compile papers/en.typ`。两份工作稿的验证说明均已更新。

形式化证明覆盖上表所列数学命题。文稿与 Lean 采用了部分不同的中间估计和证明路线。图形、十进制显示及叙述中的每一个中间数值未逐项形式化。形式化检查不判断原创性、文献优先权或期刊录用条件。工作稿沿用原署名，OpenAI 的 ChatGPT 应研究发起者要求参与推导、撰写、翻译及证明代码的实现与调试。工作稿尚未经同行评审。

## English summary

With Lean 4.19.0 and the pinned Mathlib revision, all 80 local modules compiled without errors or warnings. The 108 axiom reports cover 95 distinct declarations. The only dependencies reported are `propext`, `Classical.choice` and `Quot.sound`. Start with `LawMain.lean` and the imported `ShortcutSpectrum.lean`. The full types and reports at the entry points are recorded in `build-log.txt`. To reproduce, run the two commands in Section 4 from the extracted project directory.

The four-state expected saving is proved equal to the scaled line objective. The minimum over improving intersections in equation (1) is equivalent to the certificate definition. The verified statements include the exponent spectrum $[1,2]$, prescribed positive limiting coefficients for interior exponents, the exact first transition $p_{2858}=3/72523$, and the limiting law of $np_n$ at every continuity point. The atom at $2+2√2$ has mass $(5-3√2)/2$ in the iterated limit, with the size limit taken first. For $1<α<2$ and $c>0$, the count of positive integers $n≤X$ satisfying $n^αp_n≤c$, divided by $X^{2-α}$, tends to $c/((10+7√2)(2-α))$. For a band $(a,c]$ with $0<a<c$, replace $c$ in the numerator by $c-a$.

The asymptotic theorems allow arbitrary values below the sufficient existence bound. The auxiliary function `PathLaw.probability` uses zero on this finite prefix. The exact finite example is a separate theorem about the original `Threshold` predicate. Independent Python checks support the tables and illustrations. Some intermediate estimates differ between the manuscript and the Lean proof. The manuscript has not undergone peer review. No priority claim is made.
