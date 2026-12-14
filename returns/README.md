# Switch bounds and obstructions to re-entry for three stochastic shortcuts on a path

**路径图上三条随机捷径的切换上界与回归障碍**  
Zijia Zhang · Paper V · 14 December 2026 · Working manuscript / 研究工作稿

[中文 PDF](papers/Switches_ZH.pdf) · [English PDF](papers/Switches_EN.pdf) · [Lean entry point](ReturnMain.lean) · [Build log](build-log.txt) · [Checks](checks/audit.txt) · [Download the complete ZIP](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/main/returns/Switches_Lean4.zip) · [Paper IV](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/d45a9ff39c50a06d62e44919c86780c0141d0d7d/phase)

## What changes when a path grows? · 延长路径后会怎样？

Paper IV found global re-entry on the 18-vertex path. Keep the same two layouts A and B and append one or more vertices at either or both ends. A and B still exchange places twice. For each extension a single feasible competitor beats both for **every** availability probability in the open unit interval.

第四篇的 18 点例子中，A 失去全局最优后又重新胜出。保留原有捷径，在路径一端或两端增加任意正数个顶点，A、B 仍会两次相互反超。但对每种延长方式，都能找到同一个布局，在整个概率区间同时击败它们。这只排除了沿用这两个布局的延长方案。

![A and B exchange rank twice at orders 18 and 19. E beats both throughout the interval at order 19.](papers/extension.svg)

The chart compares only the layouts named on each row. E is not claimed to be globally optimal.  
图中各行只比较左侧列出的布局。第三行不表示 E 在所有布局中全局最优。

## Model and results · 模型与结论

Choose three distinct unit nonedges on an undirected path with $n\ge 4$ vertices. They may share endpoints. Each is independently available with probability $0<p<1$. Maximize expected savings in the sum of unordered pairwise distances. If $S,T,U$ sum the savings over states of sizes one, two and three respectively, then

$$
G(p)=p\big[S(1-p)^2+Tp(1-p)+Up^2\big],\qquad H=\binom n3.
$$

严格切换按收益组合 $(S,T,U)$ 计数，共享同一组合的不同布局不重复计数。回归允许在前后两个概率点并列最优，中间须有严格落败的概率点。

| Result / 结论 | Scope / 范围 | Lean sources |
| --- | --- | --- |
| A · At most $9H$ switches of strict leading profiles and fewer than $3H$ returns of any fixed layout | Any path · 任意路径的全局上界 | [Integral](Integral.lean), [Budget](Budget.lean), [Shortcuts](Shortcuts.lean), [Path](Path.lean) |
| B · With $H=72N^2$, a profile can return $m\ge H/288-1$ times with $2m$ switches, for every integer $N\ge2$ | Abstract monotone integer payoffs only · 抽象收益表，未证明路径可实现 | [Fractions](Fractions.lean), [Windows](Windows.lean), [Lower](Lower.lean) |
| C · Two pairwise reversals with both profiles strictly dominated throughout $0<p<1$ | All extensions of the specified 18-vertex core by at least one vertex · 固定核心的所有非平凡延长 | [Extension](Extension.lean), [TailData](TailData.lean), [Comparison](Comparison.lean) |
| D · Every optimal shortcut $(a,b)$ satisfies $\binom n2(b-a-1)\ge\lfloor n/30\rfloor^3$ with $a<b$ | All global optimizers · 每条最优捷径的跨度随规模至少线性增长 | [Block](Block.lean), [Span](Span.lean) |

The proof index in [ReturnMain.lean](ReturnMain.lean) includes `path_bounds`, `scale` and `reversals_at_every_order`. For D see `Block.all_spans` and `Block.linear_span`. All declarations are in namespace `Reentry` or its sub-namespaces.

[Order 26](Order26.lean) establishes two pairwise reversals for a scaled pair. [Order 34](Example.lean) excludes the first of the scaled layouts from global optimality for $2/3\le p<1$. Whether infinitely many path orders allow global re-entry, whether one layout can return twice on a path, and whether the path bounds are sharp remain unresolved here.

26 点只验证了指定两种布局的相对次序反转。34 点例子排除了其中一种布局在高概率区间成为全局最优。本文未证明有无穷多个路径规模出现全局回归，也未证明真实路径上的同一布局能回归两次。定理 B 的数量级结论只适用于抽象模型。

## Reproduce · 复现

Use Lean 4.19.0 via elan, Lake, Git and Python 3.10 or newer. Run from this directory in the repository or inside the extracted ZIP. Network access is needed to fetch the pinned dependencies and Mathlib cache.

安装 elan、Git 和 Python 3.10 或更高版本后，在本目录中运行以下命令。首次获取依赖需要联网。干净核验请指定新的空构建目录。

```sh
lake exe cache get
lake env python3 verify.py --jobs 3 --build-dir .proof-build
python3 checks/audit.py
```

The verifier compiles all 15 local modules and checks the 37 axiom reports against `propext`, `Classical.choice` and `Quot.sound`. It rejects proof placeholders and `native_decide` in the local proofs. The build directory can be reused to resume a run. Compare its `build-log.txt` with the [archived log](build-log.txt). Use `--jobs 1` on memory-constrained systems.

Lean 从图上行走的定义核验最短距离，直接采用独立开通的各状态权重。没有另建概率空间。独立的 [Python 程序](checks/audit.py) 以广度优先搜索核对 26 点和 34 点的指定布局及 49 组延长长度，并以有理数检查 $2\le N\le12$ 的抽象构造。有限样例用于交叉核对，通用结论由 Lean 证明。

`Path.shortest` checks shortest distances against walks. `Path.states` uses the explicit weights for independent availability, without separately constructing a probability space. The Python checks use only the standard library and test finite examples independently of Lean.

### Rebuild the manuscripts · 重排双语稿

With Typst, Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans installed, run the following from this directory.

```sh
python3 checks/figures.py
typst compile papers/zh.typ papers/Switches_ZH.pdf
typst compile papers/en.typ papers/Switches_EN.pdf
```

The author selected the research direction. ChatGPT assisted with derivations, proofs, calculations, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.  
作者选定研究方向。ChatGPT 协助推导、证明、计算、制图和双语写作。本文未经同行评审，不主张优先权。
