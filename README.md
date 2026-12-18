# 路径图上的随机捷径

**Stochastic Shortcuts on a Path**　·　Zijia Zhang　·　2026

[版本下载 · Releases](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases) · [引用 · BibTeX](papers/series.bib) · [完整研究笔记 · Research notes](RESEARCH_NOTES.md)

在一条路径上提前放置几条可能开通的捷径。开通概率改变时，怎样安排端点才能让平均最短距离最小？一个失去最优性的布局还能重新胜出吗？

Where should shortcuts be placed before we know which will open? These 43 working papers study how the optimum changes with availability and when a layout can lose and regain first place.

**阅读建议**　首次了解回归现象可从 [第 4 篇的 18 点例子](papers/04.md) 读起。[第 18 篇](papers/18.md) 给出开通概率为 1/4 时的完整分类。[第 20 篇](papers/20.md) 研究哪些回归可以排除。[第 21 篇](papers/21.md) 给出高开通概率下的回归起点和切换次数上界。[第 22 篇](papers/22.md) 说明怎样只换一条边就排除一类布局。[第 23 篇](papers/23.md) 证明了对所有正开通概率，四个端点能分开多远。[第 24 篇](papers/24.md)给出限制端点间距所付出的精确首项代价。[第 25 篇](papers/25.md)说明为什么最优三点布局重复较长边。[第 26 篇](papers/26.md)解决三次容差在临界等号处的判定。[第 27 篇](papers/27.md)判定最优间距二阶边界处的等号。[第 28 篇](papers/28.md) 给出收敛的最优布局算法、任意有限阶近似和四阶间距系数。[第 29 篇](papers/29.md) 给出绝对收敛的端点级数、显式误差界和共端点布局稳定性。[第 30 篇](papers/30.md) 把共端点最优分支延伸到 1/4，并证明两族最优值在交点不可导。[第 31 篇](papers/31.md) 确定共端点布局最后一次全局最优的概率，给出切换附近的完整分类。[第 32 篇](papers/32.md) 允许三条开通概率不同，证明何时可以排除所有共端点布局。[第 33 篇](papers/33.md) 在四分之一附近完整分类三条概率可各自变化时的最优布局，并确定最优值的不可微边界。[第 34 篇](papers/34.md) 把分类延伸至 0.24 至 0.26 的整个等概率区间附近。[第 35 篇](papers/35.md) 解决概率总和不超过 1 时的全局分配极值问题。

点击标题可查看摘要、主要结论、证明、核验日志和引用信息。第 1 篇为双语合订本。其余各篇提供中英文分册。

Select a title for the results, formalization scope, proof sources and citation. Paper 01 combines both languages in one PDF.

## 01–03　两条捷径的首个转变 · Two shortcuts and the first transition

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 01 | [路径图上两条独立随机捷径的首个最优布局转变](papers/01.md)<br>[The First Change of Optimal Layout for Two Independently Available Shortcuts on a Path](papers/01.md) | [双语 Bilingual](Two_Shortcuts_Zijia_Zhang_alphaXiv.pdf) | [Lean](lean/Paper.lean) · [ZIP](随机捷径_Lean4核验.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-01-v1) |
| 02 | [路径图上两条随机捷径的临界指数谱](papers/02.md)<br>[The exponent spectrum for two stochastic shortcuts on a path](papers/02.md) | [中文](spectrum/papers/Shortcut_Spectrum_ZH.pdf) · [EN](spectrum/papers/Shortcut_Spectrum_EN.pdf) | [Lean](spectrum/LawMain.lean) · [ZIP](spectrum/PathLaw_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-02-v1) |
| 03 | [两条随机捷径的端点谱与对数计数](papers/03.md)<br>[The endpoint spectrum and logarithmic counts for two stochastic shortcuts](papers/03.md) | [中文](endpoint/papers/Endpoint_Verified_ZH.pdf) · [EN](endpoint/papers/Endpoint_Verified_EN.pdf) | [Lean](endpoint/EndpointMain.lean) · [ZIP](endpoint/Endpoint_Verified_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-03-v1) |

## 04–08　有限路径上的最优回归 · Returns on finite paths

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 04 | [路径图上三条随机捷径的最优布局相变与回归现象](papers/04.md)<br>[Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path](papers/04.md) | [中文](phase/papers/Reentry_ZH.pdf) · [EN](phase/papers/Reentry_EN.pdf) | [Lean](phase/PhaseMain.lean) · [ZIP](phase/Reentry_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-04-v1) |
| 05 | [路径图上三条随机捷径的切换上界与回归障碍](papers/05.md)<br>[Switch bounds and obstructions to re-entry for three stochastic shortcuts on a path](papers/05.md) | [中文](returns/papers/Switches_ZH.pdf) · [EN](returns/papers/Switches_EN.pdf) | [Lean](returns/ReturnMain.lean) · [ZIP](returns/Switches_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-05-v1) |
| 06 | [26 点路径上的最优布局回归与精确采样判据](papers/06.md)<br>[Optimal re-entry on the 26-vertex path and an exact sampling test for three stochastic shortcuts](papers/06.md) | [中文](global/papers/Global_ZH.pdf) · [EN](global/papers/Global_EN.pdf) | [Lean](global/GlobalMain.lean) · [ZIP](global/Global_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-06-v1) |
| 07 | [40 点路径上的全局回归与单端点移动的临界赔率比](papers/07.md)<br>[Global re-entry on the 40-vertex path and the critical odds ratio for moving one endpoint](papers/07.md) | [中文](forty/papers/Forty_ZH.pdf) · [EN](forty/papers/Forty_EN.pdf) | [Lean](forty/FortyMain.lean) · [ZIP](forty/Forty_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-07-v1) |
| 08 | [路径上三条随机捷径的两次反超与全局最优性障碍](papers/08.md)<br>[Pairwise reversals and global obstructions in an infinite family of three-shortcut paths](papers/08.md) | [中文](ladder/papers/Ladder_ZH.pdf) · [EN](ladder/papers/Ladder_EN.pdf) | [Lean](ladder/LadderMain.lean) · [ZIP](ladder/Ladder_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-08-v1) |

## 09–13　连续极限与共端点结构 · Continuum limits and shared endpoints

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 09 | [路径上随机捷径的连续极限与最优布局回归](papers/09.md)<br>[Continuum limits and re-entry of optimal shortcut layouts on paths](papers/09.md) | [中文](continuum/papers/Continuum_ZH.pdf) · [EN](continuum/papers/Continuum_EN.pdf) | [Lean](continuum/ContinuumMain.lean) · [ZIP](continuum/Continuum_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-09-v1) |
| 10 | [三条随机捷径的最优分散尺度与回归限制](papers/10.md)<br>[Optimal spread and limits on re-entry for three stochastic shortcuts](papers/10.md) | [中文](spread/papers/Spread_ZH.pdf) · [EN](spread/papers/Spread_EN.pdf) | [Lean](spread/SpreadMain.lean) · [ZIP](spread/Spread_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-10-v1) |
| 11 | [低概率下三条随机捷径的最优排列与精确渐近系数](papers/11.md)<br>[Optimal triples of stochastic shortcuts at low availability](papers/11.md) | [中文](profile/papers/Profile_ZH.pdf) · [EN](profile/papers/Profile_EN.pdf) | [Lean](profile/ProfileMain.lean) · [ZIP](profile/Profile_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-11-v1) |
| 12 | [三条随机捷径的精确共端点结构与二阶渐近展开](papers/12.md)<br>[Exact endpoint sharing and second-order asymptotics for three stochastic shortcuts](papers/12.md) | [中文](joint/papers/Joint_ZH.pdf) · [EN](joint/papers/Joint_EN.pdf) | [Lean](joint/JointMain.lean) · [ZIP](joint/Joint_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-12-v1) |
| 13 | [三条随机捷径的共端点结构何时失效？](papers/13.md)<br>[When do three stochastic shortcuts lose their common endpoint?](papers/13.md) | [中文](hubgap/papers/Hub_ZH.pdf) · [EN](hubgap/papers/Hub_EN.pdf) | [Lean](hubgap/HubMain.lean) · [ZIP](hubgap/Hub_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-13-v1) |

## 14–34　对称性与全局最优布局 · Symmetry and global minimizers

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 14 | [三条随机捷径的单次交叉与最优四点间距](papers/14.md)<br>[A single switch between hub and crossing layouts for three stochastic shortcuts](papers/14.md) | [中文](braids/papers/Braid_ZH.pdf) · [EN](braids/papers/Braid_EN.pdf) | [Lean](braids/BraidMain.lean) · [ZIP](braids/Braid_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-14-v1) |
| 15 | [三条随机捷径的对称性破缺与共端点上界](papers/15.md)<br>[Symmetry breaking and a hub bound for three stochastic shortcuts](papers/15.md) | [中文](theta/papers/Skew_ZH.pdf) · [EN](theta/papers/Skew_EN.pdf) | [Lean](theta/SkewMain.lean) · [ZIP](theta/Skew_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-15-v1) |
| 16 | [三条随机捷径的端点分裂与严格局部最优性](papers/16.md)<br>[Endpoint splitting and strict local optimality for three stochastic shortcuts](papers/16.md) | [中文](split/papers/Split_ZH.pdf) · [EN](split/papers/Split_EN.pdf) | [Lean](split/SplitMain.lean) · [ZIP](split/Split_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-16-v1) |
| 17 | [三条随机捷径的公共交叠区间与双捷径精确下界](papers/17.md)<br>[A common interval for three stochastic shortcuts and a sharp two-shortcut bound](papers/17.md) | [中文](coregap/papers/Core_ZH.pdf) · [EN](coregap/papers/Core_EN.pdf) | [Lean](coregap/CoreMain.lean) · [ZIP](coregap/Core_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-17-v1) |
| 18 | [开通概率为四分之一时三条随机捷径的全局最优布局](papers/18.md)<br>[Global minimizers for three stochastic shortcuts at opening probability one quarter](papers/18.md) | [中文](quarter/papers/Quarter_ZH.pdf) · [EN](quarter/papers/Quarter_EN.pdf) | [Lean](quarter/Global18.lean) · [ZIP](quarter/Quarter_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-18-v1) |
| 19 | [三条随机捷径的全局稳定区间与最优站点的单调移动](papers/19.md)<br>[Global stability and monotone motion of optimal sites for three stochastic shortcuts](papers/19.md) | [中文](stability/papers/Stability_ZH.pdf) · [EN](stability/papers/Stability_EN.pdf) | [Lean](stability/MotionMain.lean) · [ZIP](stability/Stability_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-19-v1) |
| 20 | [三条随机捷径的最优布局何时无法回归？](papers/20.md)<br>[When can an optimal three-shortcut layout return?](papers/20.md) | [中文](isolation/papers/Isolation_ZH.pdf) · [EN](isolation/papers/Isolation_EN.pdf) | [Lean](isolation/IsolationMain.lean) · [ZIP](isolation/Isolation_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-20-v1) |
| 21 | [高开通概率下三条随机捷径的回归与切换上界](papers/21.md)<br>[High-probability re-entry and switch bounds for three stochastic shortcuts](papers/21.md) | [中文](terminal/papers/Terminal_ZH.pdf) · [EN](terminal/papers/Terminal_EN.pdf) | [Lean](terminal/TerminalMain.lean) · [ZIP](terminal/Terminal_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-21-v1) |
| 22 | [路径上随机捷径的替换判据与最优端点分离界](papers/22.md)<br>[Exchange bounds and endpoint separation for stochastic shortcuts on a path](papers/22.md) | [中文](exchange/papers/Exchange_ZH.pdf) · [EN](exchange/papers/Exchange_EN.pdf) | [Lean](exchange/ExchangeMain.lean) · [ZIP](exchange/Exchange_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-22-v1) |
| 23 | [三条随机捷径的四端点分离尺度与三点布局代价](papers/23.md)<br>[Four-endpoint separation and the cost of three-site layouts for stochastic shortcuts](papers/23.md) | [中文](packing/papers/Packing_ZH.pdf) · [EN](packing/papers/Packing_EN.pdf) | [Lean](packing/Finite23.lean) · [ZIP](packing/Packing_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/2f277f8fad2613a9a5fd45653dd5fdd97f111c70/packing) |
| 24 | [三条随机捷径的端点间距约束与精确渐近代价](papers/24.md)<br>[The exact asymptotic cost of limiting endpoint separation for three stochastic shortcuts](papers/24.md) | [中文](frontier/papers/Frontier_ZH.pdf) · [EN](frontier/papers/Frontier_EN.pdf) | [Lean](frontier/Threshold24.lean) · [ZIP](frontier/Frontier_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/4a129dbe9ada3ba33a9f76450e2b7b9bef5d61bd/frontier) |
| 25 | [三点布局中为何应重复较长的捷径](papers/25.md)<br>[Why the longer shortcut is repeated in optimal three-site layouts](papers/25.md) | [中文](tiebreak/papers/TieBreak_ZH.pdf) · [EN](tiebreak/papers/TieBreak_EN.pdf) | [Lean](tiebreak/TieBreakMain.lean) · [ZIP](tiebreak/TieBreak_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/b77ec67a64e32779c3db725e3f2269edd75e3579/tiebreak) |
| 26 | [三条随机捷径的间距代价修正与临界等号](papers/26.md)<br>[A fourth-order spacing law and its equality case for three stochastic shortcuts](papers/26.md) | [中文](spacing/papers/Spacing_ZH.pdf) · [EN](spacing/papers/Spacing_EN.pdf) | [Lean](spacing/SpacingMain.lean) · [ZIP](spacing/Spacing_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/c6c07583c113d37b7aaeee55291c58fd9dfe565c/spacing) |
| 27 | [三条随机捷径的最优间距三阶展开](papers/27.md)<br>[Third-order optimal spacing for three stochastic shortcuts](papers/27.md) | [中文](thirdorder/papers/ThirdOrder_ZH.pdf) · [EN](thirdorder/papers/ThirdOrder_EN.pdf) | [Lean](thirdorder/ThirdMain.lean) · [ZIP](thirdorder/ThirdOrder_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/6e1b13c84e05cfa9d2d6e883624f74bb6aefcdee/thirdorder) |
| 28 | [三条随机捷径的最优布局递推与四阶间距](papers/28.md)<br>[A convergent iteration and fourth-order spacing for three stochastic shortcuts](papers/28.md) | [中文](recurrence/papers/Recurrence_ZH.pdf) · [EN](recurrence/papers/Recurrence_EN.pdf) | [Lean](recurrence/RecurrenceMain.lean) · [ZIP](recurrence/Recurrence_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/a0bb34ad0e79519fd771638cbd8d2a81377d3b15/recurrence) |
| 29 | [三条随机捷径共端点最优布局的解析展开与稳定性](papers/29.md)<br>[Analytic expansion and stability of optimal hubs for three stochastic shortcuts](papers/29.md) | [中文](disk/papers/Disk_ZH.pdf) · [EN](disk/papers/Disk_EN.pdf) | [Lean](disk/DiskMain.lean) · [ZIP](disk/Disk_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/beb169051bfaefa747146eae0fecc954e870e576/disk) |
| 30 | [三条随机捷径的共端点最优分支与两类布局切换处的折点](papers/30.md)<br>[The optimal hub branch and a corner at a two-family switch for three stochastic shortcuts](papers/30.md) | [中文](continuation/papers/Continuation_ZH.pdf) · [EN](continuation/papers/Continuation_EN.pdf) | [Lean](continuation/ContinuationMain.lean) · [ZIP](continuation/Continuation_Lean4.zip) | [v1.1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/5de6106d445ced1c79038fdbe014b5e81df25349/continuation) |
| 31 | [三条随机捷径的最后共端点最优概率与全局相变](papers/31.md)<br>[The last optimal hub probability and a global transition for three stochastic shortcuts](papers/31.md) | [中文](transition/papers/Transition_ZH.pdf) · [EN](transition/papers/Transition_EN.pdf) | [数值复算](transition/checks/solve.py) · [Lean 包未齐](transition/README.md) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/3663fa0fa55a5a60d46a376419d5538947007cb9/transition) |
| 32 | [三条随机捷径的概率差异与共端点布局的排除](papers/32.md)<br>[When unequal opening probabilities rule out every hub on a path](papers/32.md) | [中文](straddle/papers/Straddle_ZH.pdf) · [EN](straddle/papers/Straddle_EN.pdf) | [Lean](straddle/StraddleMain.lean) · [ZIP](straddle/Straddle_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/ad040b7cc9f683b4eaca296ee1875ae9ca69cc36/straddle) |
| 33 | [开通概率接近四分之一时三条随机捷径的最优布局与不可微边界](papers/33.md)<br>[Optimal layouts and tie planes for three stochastic shortcuts near one-quarter availability](papers/33.md) | [中文](chambers/papers/Chambers_ZH.pdf) · [EN](chambers/papers/Chambers_EN.pdf) | [Lean](chambers/ChambersMain.lean) · [ZIP](chambers/Chambers_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/8821351963017d0b7b83decac0f1a7f3904323f3/chambers) |
| 34 | [三条随机捷径在共同开通概率区间附近的全局最优布局](papers/34.md)<br>[Global minimizers for three stochastic shortcuts near an interval of equal rates](papers/34.md) | [中文](tube/papers/Tube_ZH.pdf) · [EN](tube/papers/Tube_EN.pdf) | [Lean](tube/TubeMain.lean) · [TAR.XZ](tube/Tube_Lean4.tar.xz) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/e3fb9ab29f05169094fd08fc643935e71d00f456/tube) |

## 35–40　概率预算与开通方式 · Probability budgets and activation laws

[第 35 篇](papers/35.md) 至 [第 37 篇](papers/37.md) 研究三条捷径之间如何分配开通概率。[第 38 篇](papers/38.md) 将集中分配定理推广到任意有限条独立捷径。[第 39 篇](papers/39.md) 保持每条边的概率不变，优化联合分布。[第 40 篇](papers/40.md) 回到开通捷径需要走一步的有限路径，证明至少 1000 个顶点时的精确最优值。

Papers 35–37 study three rates. For any finite number of shortcuts, [Paper 38](papers/38.md) treats independent activations on the unit interval, [Paper 39](papers/39.md) optimizes dependence at fixed marginals, and [Paper 40](papers/40.md) proves exact budget optimality on finite paths of at least 1,000 vertices.

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 35 | [固定开通概率总和时三条随机捷径的最优距离极值](papers/35.md)<br>[Extremes of the optimal distance for three stochastic shortcuts with a fixed probability budget](papers/35.md) | [中文](allocation/papers/Allocation_ZH.pdf) · [EN](allocation/papers/Allocation_EN.pdf) | [Lean](allocation/AllocationMain.lean) · [ZIP](allocation/Allocation_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/78ba8340a63c911f0e3b8b2f53bb38796e5798f9/allocation) |
| 36 | [三条随机捷径的等分极值与超单位概率预算](papers/36.md)<br>[Equal allocation for three stochastic shortcuts beyond unit budget](papers/36.md) | [中文](excess/papers/Excess_ZH.pdf) · [EN](excess/papers/Excess_EN.pdf) | [Lean](excess/ExcessMain.lean) · [ZIP](excess/Excess_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/a90b611373f95d8fdc2eeae1460343c260e963fe/excess) |
| 37 | [三条随机捷径之间的严格概率转移不等式](papers/37.md)<br>[Strict probability transfers between stochastic shortcuts](papers/37.md) | [中文](transfer/papers/Transfer_ZH.pdf) · [EN](transfer/papers/Transfer_EN.pdf) | [Lean](transfer/TransferMain.lean) · [ZIP](transfer/Transfer_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/924aca7ab9f59012fb608b9cc66cc95c8c1ef862/transfer) |
| 38 | [任意条独立随机捷径的预算集中定理](papers/38.md)<br>[Budget concentration for any finite number of independent shortcuts](papers/38.md) | [中文](concentration/papers/Concentration_ZH.pdf) · [EN](concentration/papers/Concentration_EN.pdf) | [Lean](concentration/ConcentrationMain.lean) · [ZIP](concentration/Concentration_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/740fcb8d42a4f45de6f79c383dd3c67443353521/concentration) |
| 39 | [允许相关开通时随机捷径的最优联合分布](papers/39.md)<br>[Optimal joint activation laws for stochastic shortcuts](papers/39.md) | [中文](coupling/papers/Coupling_ZH.pdf) · [EN](coupling/papers/Coupling_EN.pdf) | [Lean](coupling/CouplingMain.lean) · [ZIP](coupling/Coupling_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/f6f93b578ed2c5f31e87f0bb861068258b645b91/coupling) |
| 40 | [有限路径上任意条随机捷径的精确预算最优性](papers/40.md)<br>[Exact budget optimization for stochastic shortcuts on finite paths](papers/40.md) | [中文](finitebudget/papers/FiniteBudget_ZH.pdf) · [EN](finitebudget/papers/FiniteBudget_EN.pdf) | [Lean](finitebudget/FiniteBudgetMain.lean) · [ZIP](finitebudget/FiniteBudget_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/828363aff4ce4667b0df3b128702b8cdac66c4a1/finitebudget) |

## 41–42　路径上的统一估计 · Uniform estimates on paths

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 41 | [有限路径的预算集中与百点充分界](papers/41.md)<br>[A hundred-vertex bound for budget concentration on paths](papers/41.md) | [中文](meshbound/papers/Mesh_ZH.pdf) · [EN](meshbound/papers/Mesh_EN.pdf) | [Lean](meshbound/MeshMain.lean) · [ZIP](meshbound/Mesh_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/945c773ddfa05776a5434fd98e24bb25f7533170/meshbound) |
| 42 | [独立随机捷径的概率与位置联合稳定性](papers/42.md)<br>[Joint stability of rates and positions for independent shortcuts](papers/42.md) | [中文](jointstability/papers/Stability_ZH.pdf) · [EN](jointstability/papers/Stability_EN.pdf) | [Lean](jointstability/StabilityMain.lean) · [ZIP](jointstability/Stability_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/5a1eaea0a831ed525185f7cb175fc81d4312a2fe/jointstability) |

## 43　图距离与边故障 · Graph distances and edge failures

| 编号 | 论文 · Paper | PDF | 核验 · Proofs | 版本 |
| --- | --- | --- | --- | --- |
| 43 | [单位捷径的距离收益与直径二图的刻画](papers/43.md)<br>[Distance gains from unit shortcuts characterize diameter at most two](papers/43.md) | [中文](response/papers/Response_ZH.pdf) · [EN](response/papers/Response_EN.pdf) | [Lean](response/ResponseMain.lean) · [ZIP](response/Response_Lean4.zip) | [v1](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/ee9569002a20c96e7f862e6df3b5261e03565642/response) |

## 核验范围与署名 · Scope and authorship

这些工作稿尚未经过同行评审。Lean 核验的范围以各篇定理、源码和构建日志为准。例如，[第 3 篇](papers/03.md) 的定理 A–F 已形式化，部分展开式仍为书面推导。

Zijia Zhang initiated and directed the project. ChatGPT contributed to the mathematics, formalization, computation and bilingual writing. The manuscripts disclose AI assistance and have not been peer reviewed. See each paper for the exact scope of its Lean proofs.
