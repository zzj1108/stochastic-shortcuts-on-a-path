[← 论文总目录 · All papers](README.md)

# The First Change of Optimal Layout for Two Independently Available Shortcuts on a Path

**Zijia Zhang** · [Preprint on alphaXiv](https://www.alphaxiv.org/abs/2611.stochastic-shortcuts-path-layout) · [Bilingual paper (PDF)](Two_Shortcuts_Zijia_Zhang_alphaXiv.pdf) · [中文网页证明](PROOF.md)

[Lean project](lean/) · [Proof entry point](lean/Paper.lean) · [Full verification ZIP](随机捷径_Lean4核验.zip) · [Build log](lean/build-log.txt) · [GitHub checks](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/actions/workflows/verify.yml)

《路径图上两条独立随机捷径的首个最优布局转变》

## Paper XX · 第二十篇

**When can an optimal three-shortcut layout return?**  
《三条随机捷径的最优布局何时无法回归？》 · Zijia Zhang · 17 December 2026 · Working manuscript

[English PDF](isolation/papers/Isolation_EN.pdf) · [中文 PDF](isolation/papers/Isolation_ZH.pdf) · [Proof guide / 核验说明](isolation/README.md) · [Lean entry point](isolation/IsolationMain.lean) · [Finite windows](isolation/Finite20.lean) · [Build log](isolation/build-log.txt) · [Lean and sources ZIP](isolation/Isolation_Lean4.zip)

A continuum optimizer at $p\in[0.24,0.26]$ loses at least $r(r-p)^2/400$ relative to the optimum at every $0<r\le 1$. It cannot win at any other positive probability. If two finite wins of the same layout include one in this band, their separation is $O(n^{-1/2})$. A strict intervening loss has normalized size $O(n^{-3/2})$ and requires separation $\Omega(n^{-5/2})$.

连续模型中，若某个布局在 $[0.24,0.26]$ 内最优，它就不能在其他正概率下再次最优。对有限路径，若两次最优至少一次落在该区间内，回归窗口和归一化损失都必须随规模增大而缩小。是否有无穷多个规模发生精确的全局回归仍待研究。

## Paper XIX · 第十九篇

**Global stability and monotone motion of optimal sites for three stochastic shortcuts**  
《三条随机捷径的全局稳定区间与最优站点的单调移动》 · Zijia Zhang · 16 December 2026 · Working manuscript

[English PDF](stability/papers/Stability_EN.pdf) · [中文 PDF](stability/papers/Stability_ZH.pdf) · [Proof guide / 核验说明](stability/README.md) · [Classification and motion](stability/MotionMain.lean) · [Certified coordinates](stability/StabilityMain.lean) · [Lean log](stability/build-log.txt) · [Lean and sources ZIP](stability/Stability_Lean4.zip)

For every real $p$ in $[0.24,0.26]$, the continuous problem has exactly 12 labelled minimizers. Up to reflection and relabelling they use one canonical four-site arrangement. As the common opening probability increases, the outer gaps grow and the common central span shrinks strictly. No two distinct parameters in this interval share an optimizer.

对整个闭区间 $[0.24,0.26]$，最优布局的连接方式保持不变。选取 $b-a<d-c$ 的方向，$a,c$ 严格左移，$b,d$ 严格右移。本文给出任意两个概率之间的位移界，以及五组坐标的严格误差界。区间端点是否为相变点仍待研究。

## Paper XVIII · 第十八篇

**Global minimizers for three stochastic shortcuts at opening probability one quarter**  
《开通概率为四分之一时三条随机捷径的全局最优布局》 · Zijia Zhang · 16 December 2026 · Working manuscript

[English PDF](quarter/papers/Quarter_EN.pdf) · [中文 PDF](quarter/papers/Quarter_ZH.pdf) · [Proof guide / 核验说明](quarter/README.md) · [Classification](quarter/Global18.lean) · [Count](quarter/QuarterMain.lean) · [Build log](quarter/build-log.txt) · [Complete ZIP](quarter/Quarter_Lean4.zip)

At $p=1/4$ the continuous problem has a unique optimal layout up to relabelling and reflection. All optimizers use four sites with three chords $(a,c),(a,d),(b,d)$ or their mirror images. There are exactly two unlabelled orientations and twelve labelled minimizers. Six exact cubic certificates connect Paper XVII's order reduction to Paper XVI's local estimate.

当三条免费双向捷径独立以四分之一的概率开通时，连续单位路径上的全局最优布局恰需四个站点。忽略编号后有两个互为镜像的最优布局，保留编号则恰有 12 个。Lean 证明包含全部端点重合情形。

## Paper XVII · 第十七篇

**A common interval for three stochastic shortcuts and a sharp two-shortcut bound**  
《三条随机捷径的公共交叠区间与双捷径精确下界》 · Zijia Zhang · 16 December 2026 · Working manuscript

[English PDF](coregap/papers/Core_EN.pdf) · [中文 PDF](coregap/papers/Core_ZH.pdf) · [Proof guide / 核验说明](coregap/README.md) · [Lean entry point](coregap/CoreMain.lean) · [Build log](coregap/build-log.txt) · [Complete ZIP](coregap/Core_Lean4.zip)

For $0<p\le 2/5$, every globally optimal triple has a positive common span. For $0<p\le 1/4$, its length exceeds $0.19$ and it contains $[0.499,0.501]$. This leaves six of fifteen endpoint pairings. The exact minimum with two always-open chords is $21/25-14\sqrt{14}/75$. Paper XVIII resolves the continuous case at $p=1/4$.

在整个单位区间上，全局最优的三条随机捷径必须在上述概率范围内覆盖同一段路径。由此将 15 种端点配对方式缩减为 6 种。本文也给出有限路径的充分条件。第十八篇进一步解决了 $p=1/4$ 时的连续全局问题。

## Paper XVI · 第十六篇

**Endpoint splitting and strict local optimality for three stochastic shortcuts**  
《三条随机捷径的端点分裂与严格局部最优性》 · Zijia Zhang · 16 December 2026 · Working manuscript

[English PDF](split/papers/Split_EN.pdf) · [中文 PDF](split/papers/Split_ZH.pdf) · [Proof guide / 核验说明](split/README.md) · [Lean entry point](split/SplitMain.lean) · [Build log](split/build-log.txt) · [Complete ZIP](split/Split_Lean4.zip)

Near the four-site trial of Paper XV, all six labelled endpoints may move independently by up to $0.001$. For $0.24\le p\le0.26$, restoring the shared sites saves at least $0.003p$ times the total separation. At $p=1/4$, this box has a unique minimizer using four distinct sites. The result proves strict local optimality. See Paper XVIII for the global comparison at $p=1/4$.

在第十五篇候选附近，即使六个端点独立移动，也能定量证明合回端点的收益。在 $p=1/4$ 时，给定六维区域内的唯一最优布局恰好使用四个不同的点。各坐标误差小于 $4\times10^{-12}$。第十八篇完成了该概率下的全局比较。

## Paper XV · 第十五篇

**Symmetry breaking and a hub bound for three stochastic shortcuts**  
《三条随机捷径的对称性破缺与共端点上界》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](theta/papers/Skew_EN.pdf) · [中文 PDF](theta/papers/Skew_ZH.pdf) · [Proof guide / 核验说明](theta/README.md) · [Lean entry point](theta/SkewMain.lean) · [Build log](theta/build-log.txt) · [Complete ZIP](theta/Skew_Lean4.zip)

The symmetric crossing family in Paper XIV with middle gap at least as large as both outer gaps contains no global minimizer for any $0<p<1$. The last probability admitting an optimal hub lies strictly below $0.163550351077$. At the Paper XIV tie one explicit asymmetric layout beats both family minima by more than $0.000011$. The exact last probability and the global classification remain open.

第十四篇的交点只刻画两类布局之间的竞争。本文给出一组严格改进和连续区间证书，证明共端点布局更早失去全局最优性。在有限路径上，$p=1/4$ 时，排除共端点最优布局的充分条件降至 $n\ge22876$。项目含中英文稿、135 个 Lean 模块及独立有理数复算程序。

## Paper XIV · 第十四篇

**A single switch between hub and crossing layouts for three stochastic shortcuts**  
《三条随机捷径的单次交叉与最优四点间距》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](braids/papers/Braid_EN.pdf) · [中文 PDF](braids/papers/Braid_ZH.pdf) · [Proof guide / 核验说明](braids/README.md) · [Lean entry point](braids/BraidMain.lean) · [Build log](braids/build-log.txt) · [Complete ZIP](braids/Braid_Lean4.zip)

On the unit interval, the minimum over all hubs and the minimum over a symmetric crossing family with a wide middle gap switch order exactly once. The crossing satisfies $0.222276269517<\theta<0.222276269518$. A hub cannot minimize globally when $\theta<p<1$. Other layouts may win earlier. The optimal crossing parameters are unique and strictly interior for $0<p\le 1/2$.

两类布局的最小成本只相交一次。共端点仍可能全局最优的最后一个概率至多为 $\theta$，全局转变点仍未确定。有限路径在 $p=1/4$ 且 $n\ge176250$ 时，任何最优布局都不共用同一顶点。

## Paper XIII · 第十三篇

**When do three stochastic shortcuts lose their common endpoint?**  
《三条随机捷径的共端点结构何时失效？》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](hubgap/papers/Hub_EN.pdf) · [中文 PDF](hubgap/papers/Hub_ZH.pdf) · [Proof guide / 核验说明](hubgap/README.md) · [Lean entry point](hubgap/HubMain.lean) · [Build log](hubgap/build-log.txt) · [Complete ZIP](hubgap/Hub_Lean4.zip)

On the unit interval, a unique hub orbit minimizes for $0<p\le 5\times 10^{-8}$. No hub minimizes for $0.38\le p<1$. A fixed layout with a hub can be globally optimal at most once on $(0,1]$. At $p=1/2$ no optimal triple shares a vertex on a finite path with at least 14,200 vertices.

连续模型中，最后一个允许共端点最优解的概率（限于 $p<1$）存在，位于 $[5\times10^{-8},0.38)$。同一共端点布局不可能在两个不同正概率下最优。尚未确定临界值，也未证明四点竞争布局全局最优。

## Paper XII · 第十二篇

**Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts**  
《三条随机捷径的精确共端点结构与二阶渐近展开》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](joint/papers/Joint_EN.pdf) · [中文 PDF](joint/papers/Joint_ZH.pdf) · [Proof guide / 核验说明](joint/README.md) · [Lean entry point](joint/JointMain.lean) · [Build log](joint/build-log.txt) · [Complete ZIP](joint/Joint_Lean4.zip)

For $0<p\le 10^{-16}$ every optimal continuum triple shares one endpoint exactly and is unique up to reflection and relabelling. It is strictly suboptimal at every other positive probability. We determine all four second-order coordinate corrections and show that the two outer gaps differ at second order.

在上述低概率区间，三条捷径精确共用一个端点。对称性以外的最优布局只有一种，换到任何其他正概率都会严格失去最优性。本文还给出四个坐标的二阶系数。概率上界是充分条件，两个较大概率之间的回归问题仍待解决。

## Paper XI · 第十一篇

**Optimal triples of stochastic shortcuts at low availability**  
《低概率下三条随机捷径的最优排列与精确渐近系数》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](profile/papers/Profile_EN.pdf) · [中文 PDF](profile/papers/Profile_ZH.pdf) · [Proof guide / 核验说明](profile/README.md) · [Lean entry point](profile/ProfileMain.lean) · [Build log](profile/build-log.txt) · [Complete ZIP](profile/Profile_Lean4.zip)

For every optimal continuum triple as $p\to0^+$, the smaller endpoint range is $O(p^2)$. The opposite ends are equally spaced to first order, with step $(11\sqrt{2}-12)p/7$. The gain over three copies of the best single chord is $(148-103\sqrt{2})p^3/7+O(p^4)$. Two vanishing probabilities with a common optimizer must have ratio tending to one.

第十一篇确定了低概率下三条捷径的最优排列。一侧三个端点的极差至多为常数乘以 $p^2$，另一侧在一阶近似下等距分开。固定正概率下端点是否精确重合、相近概率下是否会出现全局回归，仍待解决。

## Paper X · 第十篇

**Optimal spread and limits on re-entry for three stochastic shortcuts**  
《三条随机捷径的最优分散尺度与回归限制》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](spread/papers/Spread_EN.pdf) · [中文 PDF](spread/papers/Spread_ZH.pdf) · [Proof guide / 核验说明](spread/README.md) · [Lean entry point](spread/SpreadMain.lean) · [Build log](spread/build-log.txt) · [Complete ZIP](spread/Spread_Lean4.zip)

As availability $p$ tends to zero, the endpoint diameter of any globally optimal continuum triple is of order $p$, and its cost improvement over three copies of the best single shortcut is of order $p^3$. We give finite-path bounds and necessary tests for global re-entry. Existence of such continuum re-entry is unresolved.

低概率下，全局最优布局会向单条捷径的最佳位置靠拢，同时保持与开通概率同阶的分散程度。第十篇给出显式误差界，并限制哪些布局和概率可能发生全局回归。

## Paper IX · 第九篇

**Continuum limits and re-entry of optimal shortcut layouts on paths**  
《路径上随机捷径的连续极限与最优布局回归》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](continuum/papers/Continuum_EN.pdf) · [中文 PDF](continuum/papers/Continuum_ZH.pdf) · [Proof guide / 核验说明](continuum/README.md) · [Lean entry point](continuum/ContinuumMain.lean) · [Build log](continuum/build-log.txt) · [Complete ZIP](continuum/Continuum_Lean4.zip)

For every fixed number of shortcuts, the normalized minimum converges to the interval minimum at rate $O(1/n)$ uniformly in the availability probability. A fixed positive global re-entry gap in the interval model is equivalent to re-entry with vanishing tolerance along growing paths. Two shortcuts cannot exhibit this pattern. The three-shortcut case remains unresolved.

对任意固定条数的独立随机捷径，给出全局最优值的显式误差界与近似最优布局的极限定理。第八篇的一格移动至多产生 $p/n$ 的归一化差距。第九篇区分了名次反超、固定幅度回归和有限图上精确的全局回归。

## Paper VIII · 第八篇

**Pairwise reversals and global obstructions in an infinite family of three-shortcut paths**  
《路径上三条随机捷径的两次反超与全局最优性障碍》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](ladder/papers/Ladder_EN.pdf) · [中文 PDF](ladder/papers/Ladder_ZH.pdf) · [Proof guide / 核验说明](ladder/README.md) · [Lean entry point](ladder/LadderMain.lean) · [Build log](ladder/build-log.txt) · [Complete ZIP](ladder/Ladder_Lean4.zip)

**The scaled layouts exchange rank twice for every order $n=8k+2$ with $k\ge2$.** After a strict loss to B, A cannot regain global optimality for $k\ge4$. For $k\ge21$ neither layout is ever globally optimal. A separate stability theorem excludes a fixed neighborhood of the limiting endpoint proportions for all sufficiently large path orders.

![Each vertical span marks the probabilities where B strictly beats A. Dots are pairwise ties.](ladder/papers/reversal.svg)

把 18 点和 26 点的两个布局按同一规则放大，仍会得到两次相互反超。但在这个数列中，A 从 50 点起无法全局最优，B 从 170 点起也无法全局最优。图中只比较 A 和 B。是否有无穷多个规模发生全局回归仍待证明。

The [standalone project](ladder/) includes 67 Lean modules, 25 axiom reports, 50 verified partitions and an independent BFS audit. The manuscript discloses AI assistance and has not been peer reviewed.

## Paper VII · 第七篇

**Global re-entry on the 40-vertex path and the critical odds ratio for moving one endpoint**  
《40 点路径上的全局回归与单端点移动的临界赔率比》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](forty/papers/Forty_EN.pdf) · [中文 PDF](forty/papers/Forty_ZH.pdf) · [Proof guide / 核验说明](forty/README.md) · [Lean entry point](forty/FortyMain.lean) · [Build log](forty/build-log.txt) · [Complete ZIP](forty/Forty_Lean4.zip)

**The order-40 reversal is global.** We compare all 67,537,210 layouts and determine the full winning sets for C and D. The figure shows every winning profile for $9/4\le x=p/(1-p)\le25/4$. In the unequal-probability model we also derive a pairwise reversal criterion for the examples at orders 18, 26 and 40.

![Winning profiles L, C, D, C and R on the certified odds interval](forty/papers/phases.svg)

40 点路径上，保留 $(5,23),(5,34)$，把第三条捷径从 $(14,34)$ 移至 $(15,34)$。移动后的 D 只在 $9/11\le p\le5/6$ 全局最优。原布局 C 在两个边界与 D 并列，在中间落败，到 $p=5/6$ 回归。不同开通概率下的结论限于两两比较。

The [standalone project](forty/) contains 113 Lean modules and 30 axiom reports, plus a separate exhaustive BFS audit. The manuscript discloses AI assistance and has not been peer reviewed.

## Paper VI · 第六篇

**Optimal re-entry on the 26-vertex path and an exact sampling test for three stochastic shortcuts**  
《26 点路径上的最优布局回归与精确采样判据》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](global/papers/Global_EN.pdf) · [中文 PDF](global/papers/Global_ZH.pdf) · [Proof guide / 核验说明](global/README.md) · [Lean entry point](global/GlobalMain.lean) · [Build log](global/build-log.txt) · [Complete ZIP](global/Global_Lean4.zip)

**A layout can return to global optimality and then lose it permanently.** The 26-vertex path has 14 open phases and 13 distinct winning profiles. Only A's profile returns. For any path of order $n$, if the same layout wins at two known probabilities, a uniform grid of denominator $3\binom{n}{3}-2$ detects whether a strict loss occurs in between. In the abstract model of monotone integer payoffs a grid with one fewer division can miss a loss.

在 26 点路径的 4,455,100 种合法布局中，A 在 $p=3/5$ 最优，在 $3/4$ 落败，在 $12/13$ 回归，到 $19/20$ 已再次落败，此后不再最优。下图仅展示相图的后半段。第六篇只核验了 40 点例子中两种指定布局的相对次序，完整的回归证明见[第七篇](forty/)。

![The 26-vertex path from p = 0.55 to 0.96 with global winners 7, A, B, A, 10](global/papers/intervals.svg)

The [standalone project](global/) contains 131 Lean modules and 45 axiom reports. A separate breadth-first search checks all 4,455,100 layouts at order 26. The manuscript discloses AI assistance and has not been peer reviewed.

## Paper V · 第五篇

**Switch bounds and obstructions to re-entry for three stochastic shortcuts on a path**  
《路径图上三条随机捷径的切换上界与回归障碍》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](returns/papers/Switches_EN.pdf) · [中文 PDF](returns/papers/Switches_ZH.pdf) · [Proof guide / 核验说明](returns/README.md) · [Lean entry point](returns/ReturnMain.lean) · [Build log](returns/build-log.txt) · [Complete ZIP](returns/Switches_Lean4.zip)

**Two reversals can survive even when global re-entry disappears.** Extend the 18-vertex example of Paper IV at one or both ends, keeping the two layouts fixed on the original vertices. They still reverse rank twice, yet a third feasible layout beats both at every $0<p<1$. For any path on $n$ vertices there are at most $9\binom{n}{3}$ switches between strictly leading profiles and fewer than $3\binom{n}{3}$ global returns of one fixed layout.

保留第四篇的 A、B，在路径任一端或两端增加顶点。两者仍会相互反超两次，但一个固定的第三布局能在整个概率区间同时击败它们。第五篇还证明了任意规模下的切换和回归上界，以及每条最优捷径跨度的线性下界。上界的数量级在抽象整数收益模型下可达，真实路径上能否达到仍待研究。

The [standalone project](returns/) includes 15 Lean modules, 37 axiom reports and independent checks. The manuscript discloses AI assistance and has not been peer reviewed.

## Paper IV · 第四篇

**Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path**  
《路径图上三条随机捷径的最优布局相变与回归现象》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](phase/papers/Reentry_EN.pdf) · [中文 PDF](phase/papers/Reentry_ZH.pdf) · [Proof guide / 核验说明](phase/README.md) · [Lean entry point](phase/PhaseMain.lean) · [Build log](phase/build-log.txt) · [Complete ZIP](phase/Reentry_Lean4.zip)

**The smallest path exhibiting re-entry has 18 vertices.** With three independent unit shortcuts of common availability $0<p<1$, a fixed layout can lose global optimality and regain it. The complete diagram on $P_{18}$ has seven distinct winning profiles and eight open phases. The two final switches occur at $2/3$ and $6/7$.

在三条捷径独立、等概率开通的模型下，**18 是出现全局最优回归的最小顶点数**。下图横轴是开通概率。A 和 B 只相差一条捷径，A 在中段被 B 击败，随后重新成为全局最优。编号代表收益组合，同一组合可由不同布局实现。

![Optimal profiles on the 18-vertex path in order of increasing probability, 0 1 2 3 4 A B A](phase/papers/phases.svg)

The [standalone project](phase/) includes 164 checked Lean modules, 18 axiom reports and a separate breadth-first search audit of 1,174,428 layouts across orders 4–18. The manuscript discloses AI assistance and has not been peer reviewed.

## Paper III · 第三篇

**The endpoint spectrum and logarithmic counts for two stochastic shortcuts**  
《两条随机捷径的端点谱与对数计数》 · Zijia Zhang · 14 December 2026 · Working manuscript

[English PDF](endpoint/papers/Endpoint_Verified_EN.pdf) · [中文 PDF](endpoint/papers/Endpoint_Verified_ZH.pdf) · [Proof guide / 核验说明](endpoint/README.md) · [Lean entry point](endpoint/EndpointMain.lean) · [Build log](endpoint/build-log.txt) · [Complete ZIP](endpoint/Endpoint_Verified_Lean4.zip)

Paper III asks which finite limits of $n^2p_n$ can occur. They are exactly $(28+20\sqrt2)h$ for positive integers $h$ such that at least one of $8h-1$ and $8h+1$ is representable as $z^2-2w^2$ over the integers. Sections 10–11 give bounds on the gaps between visits and the two limiting ratios at the first level. Section 12 proves two changes of the optimal profile for three shortcuts on a path with seven vertices.

第三篇确定了 $n^2p_n$ 的全部有限子序列极限，证明可出现的档位有无穷多个，但在正整数中的自然密度为零。第 10 至 11 节给出相邻命中的间距界和第一档的精确递推规律。第 12 节研究三条捷径，在七个顶点的路径图上证明全局最优收益组合会切换两次。

The [standalone project](endpoint/) includes 104 Lean modules and 141 axiom reports. Theorems A–F have machine-checked proofs. The full expansion (8) and formulas (10), (13) and (14) remain written arguments. The manuscript discloses AI assistance and has not been peer reviewed.  
定理 A 至 F 已通过 Lean 验证。式 (8) 的完整展开以及式 (10)、(13)、(14) 仍为书面证明。工作稿已披露 AI 协助情况，尚未经过同行评审。

## Paper II · 第二篇

**The exponent spectrum for two stochastic shortcuts on a path**  
《路径图上两条随机捷径的临界指数谱》 · Zijia Zhang · 13 December 2026 · Working manuscript

[English PDF](spectrum/papers/Shortcut_Spectrum_EN.pdf) · [中文 PDF](spectrum/papers/Shortcut_Spectrum_ZH.pdf) · [Proof guide / 核验报告](spectrum/README.md) · [Lean entry point](spectrum/LawMain.lean) · [Build log](spectrum/build-log.txt) · [Complete ZIP](spectrum/PathLaw_Lean4.zip)

The first paper found two different rates for the first change of optimal layout. Which rates occur between them? The follow-up proves that the subsequential exponent spectrum is exactly $[1,2]$. For every $1<\alpha<2$ and every $C>0$, there is a strictly increasing sequence of path sizes along which $n^\alpha p_n \to C$. The paper also determines the limiting distribution of $n p_n$ and counts the sizes for which $n^\alpha p_n$ lies in a fixed interval.

第一篇论文给出了两种端点速率。后续论文证明，两者之间的每一个指数都可以实现。它还给出了 $n p_n$ 的极限分布，证明该分布在 $2+2\sqrt{2}$ 处有质量为 $(5-3\sqrt{2})/2$ 的原子，并推导出缩小窗口的计数公式。

The [standalone project](spectrum/) uses Lean 4.19.0 and Mathlib. Its archived build records 80 modules and 108 axiom reports covering 95 distinct declarations. See the [reproduction instructions](spectrum/README.md) and [independent checks](spectrum/checks/). The original paper and its separate verification project remain below. All twenty manuscripts disclose the use of ChatGPT.

## Main result of the first paper

Place two distinct unit-length shortcuts on an undirected path with $n$ vertices. Each is available independently with probability $p$. Once availability is known, journeys follow shortest paths. Which layout minimizes the expected sum of distances over all unordered vertex pairs?

Let $p_n$ be the first probability at which a competing layout ties the layout optimal for small positive $p$ and subsequently beats it. For all sufficiently large $n$,

$$
\frac{c}{n^2} \le p_n \le \frac{C}{n}.
$$

Both rates occur along infinite subsequences generated by $(z,w) \mapsto (3z+4w,2z+3w)$ with $n=z+w+2$.

| Seed | First path sizes | Asymptotic rate |
| --- | --- | --- |
| $(7,5)$ | 14, 72, 410 | $\Theta(1/n)$ |
| $(21,15)$ | 38, 212, 1226 | $\Theta(1/n^2)$ |

On the second subsequence $n^2 p_n \to 28+20\sqrt{2}$. No single exponent describes the entire sequence. For example, $p_{38}=1/25$, $p_{212}=1/793$ and $p_{1226}=1/26671$.

## Finding the first crossing

Let $S$ be the sum of the two individual savings in total distance and $T$ the saving when both shortcuts are present. The four availability outcomes give expected saving $p(1-p)S+p^2T$. For $p>0$, dividing by $p$ reduces the comparison to straight lines.

Take the lexicographically largest feasible $(S_0,T_0)$. A rival losing $L=S_0-S>0$ on single-edge savings but gaining $H=T-T_0>0$ on joint savings catches up at $p=L/(L+H)$. The earliest such crossing over all feasible layouts determines $p_n$. For example, at $n=14$ the first rival has $L=4$ and $H=5$, giving $p_{14}=4/9$. Sections 2–5 of the paper establish the bounds over all layouts.

## Reproduce the formal verification

Use **Lean 4.19.0** and **Python 3.9+**. From the repository root run the first two commands for a full rebuild. If you downloaded only the verification ZIP, extract it, open the directory containing [Paper.lean](lean/Paper.lean) and skip `cd lean`. The formal check uses only Lean and the Python standard library.

```sh
cd lean
# Full verification, including all 57 table rows
python verify.py

# Faster check of the main results and the six examples in Table 1
python verify.py --target MainExamples
```

The archived [build log](lean/build-log.txt) records 936 modules and 129 axiom-dependency reports. The full check regenerates the table for $4 \le n \le 60$ from certified data and compares it character by character with the [supplied CSV](lean/thresholds.csv). The [verification script](lean/verify.py) checks the reported dependencies against `propext`, `Classical.choice` and `Quot.sound`.

| Result | Lean sources |
| --- | --- |
| Single-shortcut stability and endpoint limits | [EndpointSquare.lean](lean/EndpointSquare.lean), [OptimumPosition.lean](lean/OptimumPosition.lean) |
| Uniform bounds and subsequences | [UniformRates.lean](lean/UniformRates.lean), [SlowThreshold.lean](lean/SlowThreshold.lean), [FastThreshold.lean](lean/FastThreshold.lean) |
| Limit constant and exclusion of a single power law | [FastLimit.lean](lean/FastLimit.lean), [NoPower.lean](lean/NoPower.lean) |
| Finite certificates and table | [LargeExamples.lean](lean/LargeExamples.lean), [Appendix/Index.lean](lean/Appendix/Index.lean) |

## Independent numerical check

From [numerics/](numerics/) with NumPy installed, run `python verify.py 4 60` to print the [threshold table](numerics/thresholds.csv) as CSV. Run `python crosscheck.py` to check small cases by breadth-first search and the two largest exclusion certificates. CSV endpoints start at 1. The paper and Lean proofs count from 0.

The [read-only workflow](.github/workflows/verify.yml) compares the archive with the published source files, rebuilds the full proof and runs the independent cross-check. [View the verification run for the initial release](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/actions/runs/49101080260).

## 中文说明

[双语 PDF](Two_Shortcuts_Zijia_Zhang_alphaXiv.pdf) 第 1–6 页为英文，第 7–12 页为中文。第 3 节证明首个转变概率的一致上下界，第 4–5 节构造两条达到不同量级的无限子序列，第 6 节给出有限算例。附录 A 列出了正文结论对应的 Lean 文件。

可以[在线阅读完整证明](PROOF.md)，也可以在 [lean/](lean/) 目录运行 `python verify.py` 可核验完整证明及 57 行数据。仅核验正文定理和表 1 的六个算例时，运行 `python verify.py --target MainExamples`。[数值复算程序](numerics/verify.py) 需要 NumPy。CSV 中的顶点编号从 1 开始，正文与 Lean 证明中的编号从 0 开始。

## AI assistance

Zijia Zhang initiated the project and requested Lean formalization. OpenAI's ChatGPT proposed the specific problem, developed the arguments, drafted and translated the paper, and generated and debugged the Lean and numerical code. See the disclosure in the manuscript.
