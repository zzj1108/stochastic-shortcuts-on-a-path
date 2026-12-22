# 第 541–560 篇 · Studies 541–560

Zijia Zhang · 2026-12-22 · 双语研究稿，未经同行评审 · Working papers, not peer reviewed

ChatGPT 协助研究、写作和形式化。Research, writing and formalization assisted by ChatGPT.

[合订本（中文）](ZH.pdf) · [English volume](EN.pdf) · [复现包 · Reproduction](proof.zip) · [联合证明 · Lean](Combined.lean) · [日志 · Log](joint.log)

## 主要结果

**假设**　在一张假想的 57 度直径二摩尔图中，固定五圈 C。每个远点按它接触的五个外邻点记录成一行，共 2970 行，每列有 55 个标号。对 p=5 或 11，将各列标号独立均分为 p 类。若对某组互异的方向 uᵢ，所有投影行都可写成 (a+b uᵢ)ᵢ，称之为模 p 仿射投影。两个素数所用的分类可独立选取。

**从投影到线性表**　第 541–548 篇用遗漏配对、有限差分与邻接方程约束单个投影。第 549 篇证明，两种投影共存时，C 必有 55 个彼得森延拓，远点表可换标为模 55 的全部非零斜率行。第 550 篇按固定列名、首两项归一为 0 和 1 计数，不按同构去重。3024 组中排除 2940 组。剩余 84 组通过的是必要条件。

**从返回置换到全图计数**　第 551–555 篇计算三支返回、它们生成的子群以及分支对的移动数。第 556–559 篇对任意饱和五圈按交段和远点层重复计数。第 560 篇在双投影假设下得到下表。活跃位置指方向在原五圈上模十一不等于两侧均值的位置。局部数为与 C 至少共三点的无标号彼得森副本数，P 为全图无标号副本数。

| 活跃位置 | 未排除方向 | 局部精确数 | P 的条件区间 |
|---:|---:|---:|---:|
| 4 | 60 | 1980 | 1980 ≤ P ≤ 266249981 |
| 5 | 24 | 605 | 605 ≤ P ≤ 266248377 |

尚未证明任何候选图一定有这样的五圈，也没有给出 84 组的图实现。没有得到 P 的无条件正下界，没有判定 57 度摩尔图是否存在。这是相互承接的研究稿，未经同行评审，不主张二十个独立的首创结果。

## Main results

**Projection hypothesis.** Fix a pentagon in a hypothetical degree-57 diameter-two Moore graph. Record the five outer neighbors of each far vertex in a five-column array with 2970 rows and 55 symbols per column. A projection modulo p partitions the symbols of each column evenly into p classes so every projected row has the form (a+b uᵢ)ᵢ for fixed distinct field elements uᵢ. Partitions may be chosen independently for the two primes.

**Rigidity.** Studies 541–548 use omitted pairs, finite differences and an adjacency equation for each prime. Study 549 shows that simultaneous projections modulo five and eleven force 55 Petersen extensions and a linear array modulo 55 with all nonzero slopes. Study 550 excludes 2940 of 3024 named direction tuples normalized at the first two columns. The remaining 84 pass a necessary test. Tuples are counted before taking isomorphisms.

**Conditional count.** Studies 551–555 analyze the triangle returns and the subgroup they generate. Studies 556–559 count deficits across intersections and distance layers for any saturated pentagon. Under both projections, Study 560 distinguishes positions differing modulo eleven from the mean of their two neighbors on the original pentagon. For four active positions (60 tuples), exactly 1980 Petersen copies meet the pentagon in at least three vertices and the total P is at most 266249981. For five (24 tuples), the local count is 605 and the total is at most 266248377.

This work does not prove that a pentagon with both projections must occur, realize any of the 84 tuples, settle existence or give a positive unconditional lower bound on P. These are linked working papers without a claim to twenty independent priority results.

## 复现和核验边界 · Reproduction and scope

解压复现包后运行 `sh replay-all.sh`。使用 Lean 4.19.0、Python 3.12 标准库及常用 Linux 命令。脚本校验 SHA-256，逐篇重跑 Lean 和 Python，核对日志，运行补充枚举，再从各篇源码与联合证明重新组装 Combined.lean。58 条单篇命题与 5 条联合命题均有公理报告。Volume560.census 由内核核验模十一的归一化方向枚举。Volume560.joint 从分支对的支撑、符号限制与计数等式推出双侧界。图论解释、遗漏投影的结构论证、置换群论证和程序完备性仍须另行审查。

Run `sh replay-all.sh` after extracting the archive. It uses Lean 4.19.0, the Python 3.12 standard library and common Linux utilities. It verifies SHA-256 digests, reruns Lean and Python per study, compares logs, tests the checker and rebuilds Combined.lean. All 58 individual and five joint statements have axiom reports. Volume560.census checks a normalized mod-eleven enumeration in the kernel. Volume560.joint derives the intervals from support, parity and incidence hypotheses. The graph interpretation, structural and group arguments and computational completeness require separate review.

**方向检查器 · Direction checker**

- `python3 verify560.py 0 1 2 8 49` 输入五个方向，首两项会自动归一化。输出可能的外圈与原圈顺序、返回比值的阶和条件区间。示例只用于演示。Input five integers with all pairwise differences invertible modulo 55. The example remains undecided. The output includes the two cycle orders, ratio orders and conditional bounds.
- `python3 verify560.py --test` 穷举 3024 组方向和每组 12 个无向圈序，同时检验仿射重标及非法输入。Tests all 3024 tuples against twelve undirected orders each, checks an affine relabelling and rejects invalid inputs. See [verify560.py](verify560.py) and [verify560.log](verify560.log).

**项目内前置结果 · Earlier studies**　[406](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/406.md) · [410](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/410.md) · [422](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/422.md) · [424](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/424.md) · [521–540](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/main/studies/521-540)

## 目录 · Index

| 编号 | 题目与正文 · Papers | Lean 命题数 |
|---:|---|---:|
| 541 | [五列远点表中遗漏标号的仿射延拓 · Affine continuation of omitted symbols in a five-column array](../../papers/541.md) | 3 |
| 542 | [外圈上的共同遗漏与投影纤维的精确大小 · Common omissions along outer cycles and exact fiber sizes](../../papers/542.md) | 3 |
| 543 | [有遗漏的正交表中按列可加函数的刚性 · Rigidity of additive column functions on incomplete arrays](../../papers/543.md) | 3 |
| 544 | [远邻接方程迫使遗漏按整类同步 · Far adjacency synchronizes omissions on entire classes](../../papers/544.md) | 3 |
| 545 | [四次差分与斜率矩阵排除非直线遗漏 · Fourth differences and a rank obstruction force collinear omissions](../../papers/545.md) | 3 |
| 546 | [统一遗漏编号与模五投影的唯一方向 · Aligned omissions and a unique direction over the field of five elements](../../papers/546.md) | 2 |
| 547 | [模十一的十四种方向及对称位置分类 · Fourteen directions over the field of eleven and their symmetry types](../../papers/547.md) | 3 |
| 548 | [同一素数下的仿射分类唯一到共同换标 · Uniqueness of the class maps at a fixed prime](../../papers/548.md) | 3 |
| 549 | [模五与模十一投影共存必迫使五圈饱和 · Coexisting projections force a saturated pentagon](../../papers/549.md) | 3 |
| 550 | [不指定圈序时排除三千零二十四组方向中的二千九百四十组 · Excluding 2940 of 3024 direction tuples without a prescribed cycle order](../../papers/550.md) | 3 |
| 551 | [线性远点表附近的三种五圈返回分布 · Three distributions of pentagon returns around a linear array](../../papers/551.md) | 3 |
| 552 | [由五列插值精确计算三支闭路群的生成元 · Exact three-branch transports from five-column interpolation](../../papers/552.md) | 3 |
| 553 | [五十五个三支返回已经生成交错群或对称群 · Fifty-five triangle returns generate the alternating or symmetric group](../../papers/553.md) | 3 |
| 554 | [相邻两组三支返回的乘积障碍 · An obstruction from two triangle returns sharing an edge](../../papers/554.md) | 3 |
| 555 | [每个活跃圈点上的八千二百五十个移动位置 · At least 8250 moved letters per active core vertex](../../papers/555.md) | 3 |
| 556 | [三支返回与五圈交段的精确缺额恒等式 · Exact deficit identities by intersection with a pentagon](../../papers/556.md) | 2 |
| 557 | [分支对上的四个例外与远点层的加权界 · Four exceptional positions per pair and a weighted far bound](../../papers/557.md) | 3 |
| 558 | [从远点回看五圈缺额的传播不等式 · Propagation of pentagon deficits viewed from far vertices](../../papers/558.md) | 2 |
| 559 | [三点交段的端点如何约束全部饱和五圈 · Endpoint constraints for every saturated pentagon](../../papers/559.md) | 4 |
| 560 | [双素数投影下彼得森副本数的双侧界 · Two-sided Petersen bounds under simultaneous projections](../../papers/560.md) | 3 |
