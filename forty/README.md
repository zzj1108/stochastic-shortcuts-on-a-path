# Global re-entry on the 40-vertex path and the critical odds ratio for moving one endpoint

**40 点路径上的全局回归与单端点移动的临界赔率比**  
Zijia Zhang · Paper VII · 14 December 2026 · Working manuscript / 研究工作稿

[中文论文](papers/Forty_ZH.pdf) · [English manuscript](papers/Forty_EN.pdf) · [Lean entry point](FortyMain.lean) · [Verification log](build-log.txt) · [Complete ZIP](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/main/forty/Forty_Lean4.zip)

## What changed since Paper VI · 从两两比较到全局最优

[Paper VI](../global/) verified the relative ordering of two layouts at order 40. We now prove exactly when each minimizes the expected sum of shortest distances over **all 67,537,210 legal layouts**. Choose three distinct nonedges before availability is realized. Path edges always work. Every edge has length one.

顶点从 0 到 39。两种布局都保留 $(5,23)$ 和 $(5,34)$。C 选 $(14,34)$，D 把这条捷径的左端点向右移一步，改选 $(15,34)$。每条捷径独立地以同一概率 $0<p<1$ 开通。目标是使所有无序点对的最短距离总和的期望最小。

![Common shortcuts above the path, C solid and D dashed below it](papers/move.svg)

Write $x=p/(1-p)$ and $P(x)=x/(1+x)$. Set $\alpha=(33-\sqrt{553})/4$ and $\delta=(\sqrt{4017}-27)/6$. The complete winning sets for C and D on $0<p<1$ are

$$
C\quad [P(\alpha),9/11]\cup[5/6,P(\delta)], \qquad D\quad [9/11,5/6].
$$

C 的两个最优区间约为 $[0.70335318,0.81818182]$ 和 $[0.83333333,0.85842314]$。D 在中间的开区间严格胜过 C，区间宽度恰为 $1/66$。两个内部分界点 C 和 D 并列最优。

![Five winning phases L C D C R against availability odds](papers/phases.svg)

The figure and table show **all** winners for $9/4\le x\le25/4$ (equivalently $9/13\le p\le25/29$). Include reflections about the midpoint and both neighbors at each transition. Winners other than C and D outside the depicted interval are not classified here.

| Odds range, endpoints included | Profile | Representative layout | $(S,T,U)$ |
| --- | --- | --- | --- |
| $[9/4,\alpha]$ | L | $(5,24),(5,34),(14,34)$ | $(11015,15739,6293)$ |
| $[\alpha,9/2]$ | C | $(5,23),(5,34),(14,34)$ | $(10881,15805,6289)$ |
| $[9/2,5]$ | D | $(5,23),(5,34),(15,34)$ | $(10746,15862,6283)$ |
| $[5,\delta]$ | C | $(5,23),(5,34),(14,34)$ | $(10881,15805,6289)$ |
| $[\delta,25/4]$ | R | $(4,23),(4,34),(15,34)$ | $(10607,15832,6292)$ |

Here $S,T,U$ sum savings over available subsets of sizes one, two and three. Dividing expected savings by $p(1-p)^2$ gives $S+Tx+Ux^2$. Three integer comparisons in the Bernstein basis certify strict losses throughout the interval. Sorting, reflection and bounds on groups of endpoints let Lean check coverage in 915 batches. [The unpruned BFS audit](checks/bfs.txt) independently finds the same eight exceptions.

## What changes if reliabilities differ? · 不同开通概率下的两两比较

Fix $f=(i,j)$ and $g=(i,n-1-i)$, then compare $(k,n-1-i)$ against $(k+1,n-1-i)$. Let $x,y$ be the availability odds of $f,g$ and fix $\lambda=y/x>0$. The movable edge has the same positive availability in both layouts. The columns below are the original saving minus the moved saving, conditional on the movable edge working.

| $n$ | $(i,j,k)$ | Neither | Only $f$ | Only $g$ | Both | Critical ratio, approximate |
| --- | --- | --- | --- | --- | --- | --- |
| 18 | $(2,10,6)$ | 24 | 3 | −19 | 2 | 0.81713550 |
| 26 | $(3,15,9)$ | 51 | 5 | −39 | 3 | 0.63280291 |
| 40 | $(5,23,14)$ | 135 | 9 | −66 | 6 | 0.99789465 |

Writing the four differences as $(a,b,-c,d)$ with positive parameters, the moved layout strictly wins for some $x>0$ on this ray exactly when

$$
\lambda > \left(\frac{\sqrt{ad}+\sqrt{ad+bc}}{c}\right)^2 .
$$

三例中只有 $g$ 开通且 $f$ 关闭时移动端点才有利。40 点的临界赔率比严格落在 0.99789465 与 0.99789466 之间。赔率比取 0.998 时仍有反超，取 0.997 时反超消失。这里变化的是赔率比，开通概率之差会随 $x$ 改变。不同概率下的结论仅限于给定两种布局的比较。是否有无穷多个出现全局回归的路径规模仍待证明。前两例的等概率全局结论见[第四篇](../phase/)和[第六篇](../global/)。

## Proof map · 形式化证明索引

All declarations are in the `Packed` namespace, with `Fast` for the grouped checks. The probabilities in the model are expressed by finite sums with independent-state weights. The algebraic threshold, strict-loss criterion and numerical comparisons are machine checked. The manuscript spells out the quadratic roots and draws the figures.

| Claim | Lean source and key declarations |
| --- | --- |
| Distances from walks, sums and packed arithmetic | [Shortcuts](Shortcuts.lean), [GraphModel](GraphModel.lean) · `graph_exact`, `cost_on_path`, `packed_score` |
| Group bounds and complete finite tests | [BoxProof](BoxProof.lean) · `encloses`, [TreeProof](TreeProof.lean) · `coverage`, [Batch](Batch.lean) · `checked` |
| Reflection, sorting and all exceptions | [Mirror](Mirror.lean), [Normalize](Normalize.lean) · `outside`, [Control](Control.lean) · `all_winners`, `envelope` |
| Exact winning windows and all phases on the certified interval | [Windows](Windows.lean) · `by_states`, `windows`, `transition`, [Diagram](Diagram.lean) · `diagram` |
| Conditional savings and critical odds | [States](States.lean) · `order18`, `order26`, `order40`, [Tilt](Tilt.lean) · `conditioning`, `criterion`, `cutoff` |
| Concrete layouts and rational bounds | [FortyMain](FortyMain.lean) · `three_cutoffs`, `narrow`, `sensitivity`, `global_return` |

## Reproduce · 复现

Use elan, Git and Python 3.10+ from this folder in the repository or extracted ZIP. The manifest pins Mathlib for Lean 4.19.0. Fetching dependencies and the Mathlib cache requires network access.

```sh
lake exe cache get
lake env python3 verify.py --jobs 3 --build-dir .proof-build
```

Use an empty directory for a clean build, or keep the directory to resume with source and dependency digests. Reduce to `--jobs 1` on smaller machines. The verifier rejects warnings, proof placeholders, native decision procedures and nonstandard axiom reports. The 915 batch statements use `decide +kernel`.

从空目录可核验 113 个本地 Lean 模块和 30 项公理依赖报告。报告仅涉及 `propext`、`Classical.choice` 和 `Quot.sound`。C++ 和 Python 为独立复算，Lean 证明不依赖它们的运行结果。

### Independent checks · 独立复算

```sh
g++ -O3 -march=native -std=c++17 -fopenmp checks/bfs.cpp -o bfs
OMP_NUM_THREADS=2 ./bfs > regenerated.txt
diff checks/bfs.txt regenerated.txt
python3 checks/certify.py > certificates.txt
diff checks/certificates.txt certificates.txt
```

The first program runs breadth-first searches for all 741 choices of a single edge, every pair and every triple. The second uses Floyd–Warshall to recompute the surviving profiles and the four conditional differences. Run Python with assertions enabled. The displayed decimal thresholds are approximations.

### Manuscripts · 双语稿

With Typst, Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans available, run

```sh
python3 checks/figures.py
typst compile papers/zh.typ papers/Forty_ZH.pdf
typst compile papers/en.typ papers/Forty_EN.pdf
```

The author initiated and directed the project. ChatGPT assisted with derivations, proofs, formalization, computation, figures and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.

作者发起并指导本项目。ChatGPT 协助数学推导、证明、形式化、计算、制图和双语写作。本文未经同行评审，不主张优先权。
