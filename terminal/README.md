# Paper XXI · High-probability re-entry and switch bounds for three stochastic shortcuts

**高开通概率下三条随机捷径的回归与切换上界**

Zijia Zhang · 17 December 2026 · Working manuscript / 研究工作稿

[中文](papers/Terminal_ZH.pdf) · [English](papers/Terminal_EN.pdf) · [Lean](TerminalMain.lean) · [Build log](build-log.txt) · [BFS audit](checks/audit.txt) · [Paper index](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/21.md)

## 结论与边界

设一条路径有 $n\ge 4$ 个顶点。三条不同的单位长度捷径以相同概率独立开通。若一个布局在 $0<p<q<r<1$ 中的 $p,r$ 处全局最优，在 $q$ 处失去最优性，称为回归。胜出时允许并列。

- 起始赔率 $x=p/(1-p)$ 满足 $8x^2<n(n-1)(2n-1)$。限制的是第一次观测。高赔率区间里仍可能有新的布局胜出。
- 若在 $q$ 处超过它的对手只移动了一个端点一格，则 $p\le 1-1/\lfloor n/2\rfloor$。若另有 $p\ge 1/2$，则 $r-p\ge 1/(n-1)^2$。
- 七点核心在两端延长后给出 $n=5L+16$ 的例子。在两两比较中，起始赔率至少为 $n/8$，两次胜出的概率间隔至多为 $49/n^2$。两种布局始终都输给第三种布局。
- 在一般的单调整数收益表模型中可求出准确的最晚起点。抽象表未必能由路径实现。
- 若所有观测的赔率都至少为 $n^{3/2}/2$，每次严格领先的得分三元组唯一且相邻两次不同，则切换次数至多为 $3n^{5/2}$。

## Results and scope

We compare expected reductions in the sum of unordered pair distances. The global return test permits tied wins and requires a strict intervening loss. All three probabilities are interior. Scores have the same order as $S+Tx+Ux^2$ at odds $x=p/(1-p)$.

The starting odds of any return are below $\sqrt{n(n-1)(2n-1)/8}$. For a rival moving one endpoint by one step, the starting odds grow at most linearly. When the start probability is at least one half, the span is at least $1/(n-1)^2$. The explicit family attains both orders for pairwise comparisons. A third layout beats both at all interior probabilities. Infinitely many path sizes with global re-entry remain an open question here.

For monotone three-item tables with integer cap $H\ge 3$, the exact maximum starting odds are the largest positive integer $k$ satisfying $(k+1)(k+2)+2\le 3H$. With $H\le 2$ no return occurs. This sharpness concerns arbitrary tables. For actual paths, the high-odds switch bound counts changes of a strictly leading profile on the restricted interval, combining identical profiles and disregarding ties.

![Seven-vertex core with one moving endpoint](papers/core.svg)

## 定理对照 · Proof map

| Manuscript | Files | Lean declarations |
| --- | --- | --- |
| §1 · Reduction | [Path](Path.lean), [Odds21](Odds21.lean) | `Path.shortest`, `Path.states`, `win_iff`, `convex_gap`, `cost_floor` |
| Thm 1 · Start | [Layers21](Layers21.lean), [Steps21](Steps21.lean), [TerminalMain](TerminalMain.lean) | `one_layer`, `path_single`, `global_return`, `no_gap`, `discrete_bound` |
| Thm 2 · One step | [Steps21](Steps21.lean), [TerminalMain](TerminalMain.lean) | `move_bound`, `move_ceiling`, `one_step`, `step_width` |
| Thm 3 · Infinite family | [Extension](Extension.lean), [Seven21](Seven21.lean), [TerminalMain](TerminalMain.lean) | `Tail.Small.adjacent`, `parabola`, `family`, `competitor` |
| Thm 4 · Tables | [Ceiling21](Ceiling21.lean), [Tight21](Tight21.lean), [TerminalMain](TerminalMain.lean) | `path_table`, `strict_cap`, `boundary`, `last_integer`, `endpoint_exception` |
| Thm 5 · Changes | [Sweep21](Sweep21.lean), [Count21](Count21.lean), [TerminalMain](TerminalMain.lean) | `Swap.ordered`, `separated`, `pair_step`, `accumulate`, `high_switches`, `late_changes` |

Names are in `Reentry.Terminal` unless indicated. The core family is in `Reentry.Tail.Small`. [Paper V](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-05-v1) supplies the five local dependencies `Shortcuts`, `Integral`, `Budget`, `Path` and `Extension`. The other nine modules develop Paper XXI. The formal model starts with an explicit sum of state weights. Its interpretation as independent Bernoulli availability, asymptotic terminology and comparisons with prior papers are explained in the text.

## 复现 · Rebuild

在解压得到的 terminal 目录内运行。需安装 elan、Python 3.9 或更高版本，首次获取依赖需要联网。构建日志来自 Lean 4.19.0 与 Mathlib v4.19.0，独立计算只用 Python 标准库。

From the extracted `terminal` directory, use elan and Python 3.9 or later. The first run needs network access for the pinned toolchain and Mathlib dependencies.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2 --build-dir .check21
python3 checks/audit.py
```

Use a fresh build directory for a clean check. Omitting `--build-dir .check21` uses a temporary directory. The verifier compiles the local import closure from source, rejects warnings and checks the declared axiom reports. A clean run recorded 14 modules and 47 reports for 45 distinct declarations. Two table results are reported in both their defining file and the entry point. Reports use only `propext`, `Classical.choice` and `Quot.sound`. The project sources do not use `sorry`, `admit`, `native_decide` or extra axioms.

[The independent audit](checks/audit.py) uses breadth-first search and exact arithmetic. It enumerates all layouts at orders 4–9, checks the seven-vertex family for L from 0 through 18, recomputes the earlier three comparisons and checks 500 table constructions. It makes no exhaustive claim about global optimality at the larger orders. See [recorded output](checks/audit.txt).

Both PDFs can be rebuilt from [Typst source](papers/main.typ) with Noto Serif CJK SC, Noto Sans CJK SC and Liberation Sans available. This edition used Typst 0.15.2.

```sh
typst compile papers/zh.typ papers/Terminal_ZH.pdf
typst compile papers/en.typ papers/Terminal_EN.pdf
```

研究工作稿，未经同行评审。Zijia Zhang 发起并指导研究。ChatGPT 参与构思、数学推导、形式化、独立复算、制图及双语写作。本文未主张文献优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted in formulating the problems, deriving proofs, formalizing results, computing checks, illustrating and drafting in both languages. This working manuscript has not been peer reviewed and makes no claim of priority.
