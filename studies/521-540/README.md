# 第 521–540 篇 · Studies 521–540

Zijia Zhang · 2026-12-22 · 双语研究稿，未经同行评审 · Working papers, not peer reviewed

ChatGPT 协助研究、写作和形式化。Research, writing and formalization assisted by ChatGPT.

[合订本（中文）](ZH.pdf) · [English volume](EN.pdf) · [复现包 · Reproduction](proof.zip) · [联合证明 · Lean](Combined.lean) · [日志 · Log](joint.log)

## 主要结果

**带指定边的补全**　对称整数矩阵 A 的阶为 q²，行和为 q−1，q≥5。令 η 为常量正交补上的特征值 t 对应的 t²+t 最大值。第 527 篇证明，η≤q+1/2−8/(4q−1) 当且仅当 A 来自一张度 q+1 的直径二摩尔图，删去指定边两端及它们的所有邻点。对角和条目符号无需预设。q=56 时门槛为 25183/446，满足即有 η=56。第 528 篇将其他宽度的限制与经典的度数定理联系起来。

**带指定五圈的补全**　第 539 篇从 2970 阶、行和 52 的对称整数矩阵 A 出发，记 D=51I+J−A²−A。带指定五圈的补全存在当且仅当每个非常量方向的特征值 t 都满足 t²+t≤33/4 或 t²+t=56，且 D 的非对角一值边各落在至少 46 点的团中。第 538 篇的两次正性检验替代了第 530 篇原用的共同邻点数上限。两个模型的唯一性都允许保持标记的同构。

**不用求谱的检验**　对 2970 点 52 正则简单图，第 540 篇只要求 D 简单且能按 54 点团分割边，这些团又可分为五组，每组把点集划分一次。从 D 可恢复经过指定五圈的彼得森子图数。第 532 篇的纠错界仅针对有效 D 的邻接表，每行至多七处变化。

没有找到满足上述条件的 57 度候选，也未证明它们不存在。未推出全图彼得森副本的无条件正下界，未排除新的闭路群。本卷是相互承接的研究工作稿，未经同行评审，不主张二十个独立的首创结果。

## Main results

**Marked edge.** Take a symmetric integral matrix A of order q² with row sums q−1 for q≥5. Let η be the maximum of t²+t over eigenvalues on the orthogonal complement of constants. Study 527 proves that η≤q+1/2−8/(4q−1) is equivalent to obtaining A by removing both ends of a marked edge and all their neighbors from a diameter-two Moore graph of degree q+1. No diagonal or sign restriction is needed. For q=56 the threshold is 25183/446 and meeting it forces η=56.

**Marked pentagon.** Study 539 takes a symmetric integral A of order 2970 and row sums 52, with D=51I+J−A²−A. Completion is equivalent to t²+t≤33/4 or t²+t=56 for every nonconstant eigenvalue, together with a clique of size at least 46 through every off-diagonal one of D. Study 538 removes the codegree hypotheses used earlier. Both completions are unique up to isomorphism preserving the marking.

**An incidence test.** For simple 52-regular input, Study 540 instead requires D to be simple with its edges partitioned into cliques of size 54 arranged in five parallel classes. Each class partitions the point set. D determines the number of Petersen copies containing the marked pentagon. The seven-error guarantee of Study 532 applies per row of an otherwise valid D.

The degree-57 case is neither constructed nor ruled out. No positive unconditional Petersen bound or further exclusion of a holonomy group is claimed. These are linked working papers with no claim to twenty independent priority results.

## 背景文献 · Background

- [Hoffman and Singleton (1960)](https://doi.org/10.1147/rd.45.0497) · diameter-two degree restriction.
- [Jurišić and Vidali (2019), Theorem 7](https://doi.org/10.1016/j.ejc.2018.02.018) · established distance-regular equivalence and edge reconstruction. Studies 521–528 investigate a spectral inequality as input.
- [第 406 篇 · Study 406](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/papers/406.md) · pentagon permutations and Petersen extensions.

## 复现和核验边界 · Reproduction and scope

解压复现包后运行 `sh replay-all.sh`。使用 Lean 4.19.0、Python 3.12、NumPy 和标准 Linux 命令。脚本校验摘要、逐篇重跑 Lean 和 Python，核对日志，运行补充测试，重新组装联合源码并核对结果。单篇共 68 个 Lean 命题，另有 7 个联合命题，均有公理报告。联合证明包括任意长度列表的超额平方和不等式、整线提取及由各分块恒等式推出三类点的全部点对方程。分块恒等式是最后一项的输入。谱分解、图论结构推导及程序完备性仍须独立审查。

Extract the archive and run `sh replay-all.sh` with Lean 4.19.0, Python 3.12, NumPy and common Linux utilities. It verifies digests, replays each study and the extra tests, then regenerates the combined source and compares logs. The 68 individual and seven joint Lean statements include axiom reports. Joint proofs include list inequalities, a full-line certificate and the assembly of all vertex pairs from assumed block equations. The graph and spectral derivations and computational completeness require independent review.

**候选图检查器**　运行 `python3 verify540.py adjacency.json`。输入是长度 2970 的 JSON 数组，第 i 项列出编号从零开始的 52 个不同邻点。通过时输出补全邻接表、五圈顶点、循环长度和该圈的彼得森延拓数。最后直接检查 3250 点图的度与二步覆盖。`--test` 使用合成的 2970 点关联表测试线识别，在三度及七度图上测试最终方程，并拒绝一个有三角形的输入。合成关联表不提供 A，没有 57 度正例。

**Candidate checker.** Run `python3 verify540.py adjacency.json` on a JSON array of 2970 adjacency lists with 52 distinct zero-based neighbors each. On acceptance it outputs the completed adjacency, marked vertices, permutation cycle sizes and Petersen count, with an independent degree and two-step check. The `--test` option uses synthetic incidence data for the line decoder, degree-three and degree-seven examples for the final graph test and a negative circulant test. Synthetic incidence alone supplies no candidate A. No positive degree-57 end-to-end test is available.

## 目录 · Index

| 编号 | 题目与正文 · Papers | Lean 命题数 |
|---:|---|---:|
| 521 | [任意对角的整数矩阵如何恢复简单图 · Recovering simple adjacency with unrestricted integral diagonal](../../papers/521.md) | 4 |
| 522 | [四点测试与每个缺口邻域的边数界 · A four-point test and an edge bound in every gap neighborhood](../../papers/522.md) | 3 |
| 523 | [邻域补图中的奇圈代价与两个满团 · The cost of an odd cycle and two full cliques](../../papers/523.md) | 3 |
| 524 | [由满装闭邻域唯一恢复行列坐标 · Recovering unique grid coordinates from perfect codes](../../papers/524.md) | 3 |
| 525 | [带指定边的摩尔补全与 56.464 谱界 · Moore completion at a marked edge under a 56.464 spectral bound](../../papers/525.md) | 3 |
| 526 | [任意方阵宽度的谱移位与两个负坐标 · A spectral shift for every grid width and two negative coordinates](../../papers/526.md) | 4 |
| 527 | [所有宽度至少五的带边补全定理 · Marked-edge completion for every width at least five](../../papers/527.md) | 4 |
| 528 | [从摩尔度数限制到整数矩阵的严格谱下界 · Strict bounds for integral matrices from the Moore degree restriction](../../papers/528.md) | 3 |
| 529 | [删去五圈及邻域后留下的五重关联结构 · Five incidences per point after deleting a pentagon and its neighbors](../../papers/529.md) | 3 |
| 530 | [从四十六点局部见证恢复全部五十四点线 · Reconstructing all lines from local witnesses of size 46](../../papers/530.md) | 3 |
| 531 | [两个未覆盖点如何排除多余的直线 · Two uncovered points rule out excess lines](../../papers/531.md) | 4 |
| 532 | [用公共邻域内的度数提取直线并纠正邻接错误 · Extracting lines by local degrees and correcting adjacency errors](../../papers/532.md) | 3 |
| 533 | [至多一百零八点的集合何时含有整条线 · When a set of at most 108 points must contain a whole line](../../papers/533.md) | 3 |
| 534 | [关联列空间中小支撑零一向量的完整分类 · Small binary vectors in the real incidence space](../../papers/534.md) | 4 |
| 535 | [未覆盖集唯一决定二正则邻接 · Uncovered sets determine a unique two-regular graph](../../papers/535.md) | 3 |
| 536 | [由余项矩阵的正性恢复五组平行线 · Positivity of a residual matrix recovers five parallel classes](../../papers/536.md) | 3 |
| 537 | [由五个平行类唯一补回指定五圈 · Unique restoration of a marked pentagon from five parallel classes](../../papers/537.md) | 3 |
| 538 | [两次正性测试排除大团重叠 · Two positivity tests exclude overlaps of large cliques](../../papers/538.md) | 4 |
| 539 | [二千九百七十点余图的指定五圈补全定理 · A marked pentagon completion theorem on 2970 vertices](../../papers/539.md) | 4 |
| 540 | [不用谱计算的五圈补全与彼得森计数 · Pentagon completion and Petersen counts without computing spectra](../../papers/540.md) | 4 |
