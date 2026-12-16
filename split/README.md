# Endpoint splitting and strict local optimality for three stochastic shortcuts

《三条随机捷径的端点分裂与严格局部最优性》  
Zijia Zhang · Paper XVI · 16 December 2026 · Working manuscript

[中文全文](papers/Split_ZH.pdf) · [English paper](papers/Split_EN.pdf) · [Lean main theorem](SplitMain.lean) · [Complete ZIP](Split_Lean4.zip) · [Build log](build-log.txt) · [Exact checks](checks/audit.txt) · [Paper XV](../theta/)

![Separating and restoring the two shared endpoints](papers/fusion.svg)

## What is proved

Each of three free bidirectional shortcuts on the unit interval opens independently with probability $p$. The objective $E_p$ is expected shortest-path distance between two independent uniform points. In the drawing, panel A shows a split and panel B restores shared endpoints. The separations are exaggerated.

Write $z=(a,b,c,d)$, $V=((a,c),(x,y),(b,d))$ and $W(z)=((a,c),(a,d),(b,d))$. Let $z_0=(0.174771,0.281289,0.681191,0.832689)$ from Paper XV. Allow each of the six coordinates of the labelled triple to move independently by at most $0.001$ relative to $W(z_0)$. This closed box is $\Omega$. Set $s=|x-a|$ and $t=|y-d|$.

* For $0.24\le p\le 0.26$, restoring both shared ends at fixed $z$ saves at least $0.003p(s+t)$ throughout $\Omega$.
* At $p=1/4$ the unique minimum in $\Omega$ uses four distinct sites. Each component of the minimizer $z_\ast$ is within $4\cdot10^{-12}$ of the corresponding rational entry below. A closed ball of radius $0.0005$ in the six endpoint coordinates with the maximum norm is contained in $\Omega$ around $W(z_\ast)$.

| $a$ | $b$ | $c$ | $d$ |
| --- | --- | --- | --- |
| 0.174770954648 | 0.281288827615 | 0.681191163258 | 0.832688881121 |

For every $V\in\Omega$ the quantitative bound at $p=1/4$ is

$$
E_{1/4}(V)-E_{1/4}(W(z_\ast))\ \ge\ \frac{\lVert z-z_\ast\rVert_2^2}{48}+\frac{3}{4000}(s+t).
$$

This proves strict local optimality. The arguments leave open the global optimum over all triples and the number of sites it needs. The comparison with Paper XV concerns a trial layout. Its cost exceeds that of the displayed rational vector by about $1.36442\cdot 10^{-14}$.

## 中文摘要

在单位区间上加三条免费双向捷径，每条以概率 $p$ 独立开通。以第十五篇的四点候选为中心，六个带标号的端点各自允许移动至多 $0.001$。图 A 表示拆开中央弦的两个端点，图 B 表示合回。图中放大了拆分距离。

当 $0.24\le p\le0.26$ 时，合回端点至少节省 $0.003p(s+t)$ 的期望距离，其中 $s,t$ 为拆分距离。在 $p=1/4$ 时，整个六维区域内的最优布局唯一，恰有四个不同的点。上表给出的各坐标误差小于 $4\times10^{-12}$。从这个最优布局出发，六个端点各自移动不超过 $0.0005$ 时，任何实际改变都会使成本升高。区域外是否存在更优布局仍然开放。

## Proof guide / 证明索引

| Result / 结果 | Lean source |
| --- | --- |
| Integrating empty segments / 区间积分 | [Vacant](Vacant.lean), [Tents16](Tents16.lean), [Rect16](Rect16.lean), [Cells16](Cells16.lean) |
| Two open chords / 两条弦开通 | [PairSites](PairSites.lean), [PairDefs](PairDefs.lean), [PolyIn](PolyIn.lean), [PolyOut](PolyOut.lean) |
| All-open lower bound and reduction / 全开下界及分解 | [Chain16](Chain16.lean), [Edge16](Edge16.lean) |
| Directional bounds / 四种方向 | [Factors16](Factors16.lean), [L in](RateLIn.lean), [L out](RateLOut.lean), [R in](RateRIn.lean), [R out](RateROut.lean), [Fold16](Fold16.lean) |
| Cubic and curvature / 三次多项式与曲率 | [Energy16](Energy16.lean), [Curvature16](Curvature16.lean), [Taylor16](Taylor16.lean) |
| Attainment, location and uniqueness / 取到最小值、定位与唯一性 | [Domain16](Domain16.lean), [Attained16](Attained16.lean), [Locate16](Locate16.lean), [Sharp16](Sharp16.lean), [Rigid16](Rigid16.lean) |
| Local minimum and comparison / 局部最优与比较 | [Strict16](Strict16.lean), [Value16](Value16.lean), [SplitMain](SplitMain.lean) |

## Reproduction / 复现

From this directory, or inside `split/` after extraction, use Lean 4.19.0, Lake, Git and Python 3. The Mathlib revision is pinned. Allow network access for dependencies. Use a fresh build directory when checking from scratch.  
在本目录或解压后的 `split/` 内运行。首次运行需要联网获取依赖，完整重建请使用新的构建目录。

```sh
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir check
```

The [verifier](verify.py) follows imports from `SplitMain`. Compare `check/build-log.txt` with the [archived log](build-log.txt). The local run checked all 164 project modules, including 29 additions to Paper XV. There are 312 axiom reports for 283 distinct declarations. The reports use only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects proof placeholders, nonstandard reported axioms, errors and warnings. This log records a local build.

本次本地核验覆盖全部 164 个模块，其中新增 29 个。312 条公理报告涉及 283 个不同声明。入口定理为 `LimitPath.endpoint_split16`，概率区间结论为 `LimitPath.saves16`。

For the optional independent check, install SymPy (tested with 1.14.0). The [polygon integrator](checks/integration.py) uses rational arithmetic. [Symbolic calculations](checks/algebra.py) reproduce the rates, the curvature bounds and the cost comparison.  
另可安装 SymPy 后运行以下命令，核对 [235 个双弦算例及 24 个拆分样例](checks/audit.txt)。这些抽查独立于 Lean 的区间证明。

```sh
python3 -B checks/audit.py
```

To rebuild the manuscripts, use Typst 0.15.2 with Libertinus Serif, Noto Sans CJK SC, Noto Serif CJK SC and DejaVu Sans. The [source](papers/main.typ) produces both language versions.  
以下命令重新生成插图和中英文稿件。

```sh
python3 -B checks/figures.py
typst compile papers/en.typ papers/Split_EN.pdf
typst compile papers/zh.typ papers/Split_ZH.pdf
```

Zijia Zhang initiated and directed the project. ChatGPT contributed to the question, derivations, proofs, Lean development, checks, figures and writing in both languages. This working manuscript has not been peer reviewed and makes no claim of priority.  
Zijia Zhang 发起并指导项目。ChatGPT 参与提出问题、推导、证明、形式化、复算、制图与双语写作。本文是未经同行评审的研究工作稿，不主张优先权。
