# 第 481–500 篇 · Studies 481–500

Zijia Zhang · 2026-12-22 · 双语研究稿，未经同行评审 · Working papers, not peer reviewed

ChatGPT 协助研究、写作和形式化。Research, writing and formalization assisted by ChatGPT.

[合订本（中文）](ZH.pdf) · [English volume](EN.pdf) · [复现包 · Reproduction](proof.zip) · [联合证明 · Lean](Combined.lean) · [日志 · Log](joint.log)

## 本卷的三个结果

1. 第 481–492 篇给出带指定非边的补全判据。对任意 3080 点 54 正则简单图，若邻接矩阵在常量正交补上的每个特征值 t 都满足 40(t²+t) ≤ 2241，则它能唯一补成带指定非边的 57 度直径二摩尔图。逆向成立。本文没有构造达到该界的图。
2. 第 493–496 篇排除第 446 篇的两张局部零副本表及其群平移推广。按原标号，任一真实格点配色与这两张表各至少相差 97 格。
3. 第 497–500 篇以三步路、删点六次迹及谱半径检测彼得森副本。如果全图同时有不在任何副本中的非边，以及在 1540 个副本中的非边，则至少有 9574 条非边在这两个极端之间。全空情形仍未排除。

## Results and limitations

1. Studies 481–492 give a criterion for marked completion. A simple 54-regular graph of order 3080 admits a unique marked degree-57 Moore completion exactly when every adjacency eigenvalue t on the complement of constants satisfies 40(t²+t) ≤ 2241. No graph attaining this bound is constructed.
2. Studies 493–496 rule out both tables in Study 446 and their group translation extensions. Under the given labels at least 97 entries of either table must change before completion can be possible.
3. Studies 497–500 detect Petersen copies by paths, sixth traces and spectral radii after pair deletion. If nonedges in no copy and nonedges in 1540 copies coexist, at least 9574 nonedges are intermediate. The all-empty case is open.

## 复核 · Reproduction

下载复现包并解压，在根目录执行 `sh replay-all.sh`。环境为 Lean 4.19.0、Python 3.12、NumPy 和常用 Linux 命令。先核验文件摘要，再逐篇比较 Lean 与程序输出，最后从二十份源码和附加证明重新生成联合文件并比较。用其他版本或平台时，日志格式可能有差异。

Extract proof.zip and run `sh replay-all.sh` at its root with Lean 4.19.0, Python 3.12, NumPy and standard Linux utilities. The replay checks digests, compares Lean and Python outputs for each paper, reassembles the joint source and compares the joint log. Log formatting may vary across platforms.

单篇共 69 个 Lean 命题。联合文件保留这些命题，并增加 3 个证明，分别处理多项式证书的逐项推论、局部分类和局部计数列表的上下界。形式化范围限于源码中的命题与显式假设。图的重建、谱投影、主子式推导和程序完备性等内容仍需独立审查。单篇目录含中英文 Markdown、源码、程序、日志和独立复现包。PDF 独立提供。

There are 69 individual Lean statements and three further proofs for certificate entries, local classification and aggregation over lists. Formal coverage is limited to the exact claims and hypotheses in the source. Reconstruction, spectral projectors, minor identities and computational completeness still require independent review. Numbered folders include bilingual Markdown, code, logs and individual archives. PDFs are provided separately.

## 目录 · Index

| 编号 | 题目与正文 · Papers | Lean 命题数 |
|---:|---|---:|
| 481 | [一条非边上的三千零八十点重建定理 · Reconstruction from 3080 cells at one nonedge](../../papers/481.md) | 3 |
| 482 | [由共同邻点的缺口恢复三类直线 · Recovering three line systems from missing common neighbors](../../papers/482.md) | 4 |
| 483 | [缺口图的长线分解与一因子分解 · Long lines in the gap graph and a forced one-factorization](../../papers/483.md) | 4 |
| 484 | [短线交图的禁三角形恒等式 · A triangle obstruction for the short-line intersection graph](../../papers/484.md) | 3 |
| 485 | [从短线交图强制恢复配对的两侧 · Forcing the two sides and their pairing from short lines](../../papers/485.md) | 4 |
| 486 | [用遗漏矩阵排除特征值一并完成唯一补全 · Excluding eigenvalue one by omissions and completing the graph uniquely](../../papers/486.md) | 4 |
| 487 | [从缺口图的共同邻点数直接读出彼得森副本 · Reading Petersen copies directly from codegrees in the gap graph](../../papers/487.md) | 3 |
| 488 | [只用距离与共同邻点数的摩尔图补全判据 · A Moore completion test using only distances and codegrees](../../papers/488.md) | 4 |
| 489 | [非边格点图的六个特征值及其重数 · The six eigenvalues of a nonedge cell graph and their multiplicities](../../papers/489.md) | 3 |
| 490 | [六值谱足以判定带标记的摩尔图补全 · Six eigenvalues with multiplicities characterize marked Moore completion](../../papers/490.md) | 4 |
| 491 | [只用一个谱界的补全定理与严格间隙 · A single spectral bound for completion and a strict gap](../../papers/491.md) | 4 |
| 492 | [谱界自动排除三圈和四圈 · The spectral bound itself excludes triangles and quadrangles](../../papers/492.md) | 3 |
| 493 | [非边三类关联列的整数生成定理 · Integral generation by the three incidences at a nonedge](../../papers/493.md) | 3 |
| 494 | [同时排除第 446 篇两族零副本表的全部群平移推广 · Excluding both zero-copy tables of Study 446 and all group translations](../../papers/494.md) | 3 |
| 495 | [近似群平移的定量排除与九十七格门槛 · A quantitative obstruction to approximate translations and the 97-cell threshold](../../papers/495.md) | 3 |
| 496 | [二元切分的六十格障碍与八元投影 · A sixty-cell obstruction for binary cuts and projection from eight labels](../../papers/496.md) | 4 |
| 497 | [五十四条三步路与换位循环的恢复 · Fifty-four three-step paths and recovery of permutation cycles](../../papers/497.md) | 3 |
| 498 | [仅用删两点后的六次迹检测彼得森副本 · Detecting Petersen copies by a sixth trace after deleting two cells](../../papers/498.md) | 3 |
| 499 | [删两点后的谱半径只有六、七或八种 · Exactly six, seven or eight spectral radii after deleting pairs](../../papers/499.md) | 3 |
| 500 | [局部谱半径的三种状态与全图的 9574 对下界 · Three local spectral states and a global lower bound of 9574 mixed pairs](../../papers/500.md) | 4 |
