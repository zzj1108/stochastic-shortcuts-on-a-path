# 第 461–480 篇 · Studies 461–480

Zijia Zhang · 2026-12-22 · 双语研究稿，未经同行评审 · Working papers, not peer reviewed

ChatGPT 协助研究、写作和形式化。Research, writing and formalization assisted by ChatGPT.

[合订本（中文）](ZH.pdf) · [English volume](EN.pdf) · [复现包 · Reproduction](proof.zip) · [联合证明 · Lean](Combined.lean) · [日志 · Log](joint.log)

## 从第 440 篇的门槛到本卷的限制

假设存在 57 度直径二摩尔图，P 表示其无标号彼得森子图数。第 461–470 篇建立非边上的诱导匹配图，推导完整谱，并由未压缩的邻接数据重建原图。谱由参数固定，不能直接读出三角形的根分布。

第 471–480 篇把不能补成彼得森图的六圈映至后继六圈。第 474 篇证明逐边守恒。第 477 篇证明 10P + 112284480m ≥ 2662660000，m 是第 477 篇十二点构型的最大点不交打包数。第 480 篇中 W 是由五个不同六圈组成的有序后继链数，M 是四周期数。P 为零时同时要求 m ≥ 24 与 W + 4M = 2662660000。尚未排除这一组合，未得到无条件正下界，也未达到第 440 篇排除对称群的门槛。

## What the counts imply

Assume a degree-57 diameter-two Moore graph exists. Let P count unlabeled Petersen copies. Studies 461–470 derive a parameter-determined spectrum on the nonedges and recover the graph from the full adjacency data. The spectrum alone does not give the root distribution of triangles.

Studies 471–480 map nonterminal hexagons to successors. Study 474 gives edge conservation. Study 477 gives 10P + 112284480m ≥ 2662660000, where m is the maximum vertex-disjoint packing of its twelve-vertex configurations. Study 480 counts ordered chains W of five distinct hexagons and period-four orbits M. Zero copies require both m ≥ 24 and W + 4M = 2662660000. Their coexistence has not been excluded. Neither a positive unconditional bound nor the threshold of Study 440 follows.

## 复核 · Reproduction

下载复现包并解压，在根目录执行 `sh replay-all.sh`。环境为 Lean 4.19.0、Python 3.12、NumPy 和常用 Linux 命令。先核验文件摘要，再逐篇比较 Lean 与程序输出，最后从二十份源码和附加证明重新生成联合文件并比较。用其他版本或平台时，日志格式可能有差异。

Extract proof.zip and run `sh replay-all.sh` at its root with Lean 4.19.0, Python 3.12, NumPy and standard Linux utilities. The replay checks digests, compares Lean and Python outputs for each paper, reassembles the joint source and compares the joint log. Log formatting may vary across platforms.

单篇共 65 个 Lean 命题。联合文件保留全部命题并增加 3 个证明，从入度列表求出总盈余，联合打包与分层的界，并联系二步路偏差。形式化检验以实际定理和显式假设为限。图到算子的建模、几何对应、引文和 Python 枚举完备性未全部形式化。单篇目录以论文号命名，含双语 Markdown、源码、程序、日志和独立复现包。PDF 独立提供。

The 65 individual Lean statements are joined by three additional proofs about the indegree list, simultaneous packing and layer bounds, and path discrepancy. Formal coverage is limited to the stated theorems under explicit hypotheses. Graph-to-operator models, geometric correspondences, references and completeness of Python enumerations are not fully mechanized. Numbered folders include bilingual Markdown, source, scripts, logs and individual archives. PDFs are provided separately.

## 目录 · Index

| 编号 | 题目与正文 · Papers | Lean 命题数 |
|---:|---|---:|
| 461 | [非边上的诱导匹配图与六圈的唯一分解 · The induced matching graph on nonedges and unique hexagon completion](../../papers/461.md) | 3 |
| 462 | [诱导匹配图的分根分解与单色三角形判据 · A root decomposition and a monochromatic triangle criterion](../../papers/462.md) | 3 |
| 463 | [中心投影的无重复性与两组入射算子 · Injective center projection and two incidence operators](../../papers/463.md) | 3 |
| 464 | [端点与中心空间的精确维数及四个特征值 · Exact dimension and four eigenvalues from endpoints and centers](../../papers/464.md) | 3 |
| 465 | [非边压缩中的第三条交叉边与精确修正 · Correcting the nonedge compression for a third cross edge](../../papers/465.md) | 3 |
| 466 | [平衡边空间与两种压缩的联合满射 · Balanced edges and joint surjectivity of two compressions](../../papers/466.md) | 3 |
| 467 | [旗标反向与特征多项式的一个二次因子 · Reversal on flags and a quadratic factor of the spectrum](../../papers/467.md) | 3 |
| 468 | [五百一十八万七千阶诱导匹配图的完整谱 · The complete spectrum of the induced matching graph on 5187000 vertices](../../papers/468.md) | 3 |
| 469 | [从共同邻点数识别非边的端点交叠 · Recognizing endpoint overlaps from common-neighbor counts](../../papers/469.md) | 3 |
| 470 | [从无标号匹配图恢复原图与局部误差容限 · Recovering the original graph with a local error tolerance](../../papers/470.md) | 3 |
| 471 | [六圈的后继与十五点诱导子图计数 · Successors of hexagons and counting induced fifteen-vertex subgraphs](../../papers/471.md) | 3 |
| 472 | [三棱柱覆盖精确给出六圈的前驱数 · A triangular prism cover counts all predecessors of a hexagon](../../papers/472.md) | 3 |
| 473 | [三棱柱的连通分量、极端前驱数与局部反例 · Prism components, extremal indegrees and local counterexamples](../../papers/473.md) | 4 |
| 474 | [六圈入度的逐边守恒与彼得森局部计数 · Edge conservation of hexagon indegrees and local Petersen counts](../../papers/474.md) | 4 |
| 475 | [二步路上的前驱分解与无前驱六圈的下界 · Decomposing two-step paths to bound the number of source hexagons](../../papers/475.md) | 4 |
| 476 | [高入度六圈迫使多少无前驱圈与它相交 · How many source hexagons must meet a high-indegree hexagon?](../../papers/476.md) | 4 |
| 477 | [彼得森计数与二十四个点不交的十二点构型 · A Petersen bound from packing twenty-four disjoint twelve-vertex configurations](../../papers/477.md) | 3 |
| 478 | [六圈后继的最短可能周期与刚性二十四点子图 · The shortest possible successor period and a rigid 24-vertex subgraph](../../papers/478.md) | 3 |
| 479 | [四周期外部公共邻点的 3293 种分组 · The 3293 ways to group external common neighbors of a period four](../../papers/479.md) | 3 |
| 480 | [五个不同六圈的连续后继与彼得森数的四重下界 · Chains of five distinct hexagons and four lower bounds on the Petersen count](../../papers/480.md) | 4 |
