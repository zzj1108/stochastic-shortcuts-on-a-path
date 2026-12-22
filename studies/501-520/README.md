# 第 501–520 篇 · Studies 501–520

Zijia Zhang · 2026-12-22 · 双语研究稿，未经同行评审 · Working papers, not peer reviewed

ChatGPT 协助研究、写作和形式化。Research, writing and formalization assisted by ChatGPT.

[合订本（中文）](ZH.pdf) · [English volume](EN.pdf) · [复现包 · Reproduction](proof.zip) · [联合证明 · Lean](Combined.lean) · [日志 · Log](joint.log)

## 本卷的三个结果

在各模型中，取常量向量的正交补上所有特征值 t 的 t²+t 最大值，记为 η。若主特征值有重数，保留其中正交于常量向量的部分。

1. 第 501–506 篇把 3080 点 54 正则简单图的带标记非边补全判据由 η≤56.025 放宽到 η≤56.21。使用了前卷第 483–486、489 篇。
2. 第 507–515 篇对 3192 点 56 正则简单图证明，η≤57 等价于可将图唯一补全为带指定根的 57 度直径二摩尔图。补全添加根及其 57 个邻点，唯一性按保根同构理解。证明用到符号坐标的容量限制、加权迹和相邻子集层的覆盖。
3. 第 516–520 篇推广至 3192 阶、零对角、行和 56 的对称整数矩阵。η≤57+1/226 迫使矩阵为可补全的简单图邻接矩阵且 η=56。实对称矩阵若阶数、对角、行和相同，η≤57，且逐项取最近整数造成的算子范数误差至多 1/3500，则舍入后也能补全。

本卷没有构造满足条件的矩阵，也未证明彼得森子图数的全局正下界。最后一组采用 Vijayakumar 的十点定理。第 518 篇给出无需树枚举的 1/350 间隙，第 519 篇用 187 棵树加强至 1/226。

## Results and limitations

Use η for the maximum of t²+t on the orthogonal complement of constants. Retain any additional copies of the principal eigenvalue.

1. Studies 501–506 relax the marked nonedge completion criterion for simple 54-regular graphs of order 3080 from η≤56.025 to η≤56.21, using Studies 483–486 and 489.
2. Studies 507–515 show that a simple 56-regular graph of order 3192 admits a unique rooted degree-57 Moore completion of diameter two exactly when η≤57. Restore the root and its 57 neighbors. Uniqueness is up to rooted isomorphism. The proof uses a bound on signed coordinate occupancy, a weighted trace and a cover of consecutive subset levels.
3. Studies 516–520 treat symmetric integral matrices of order 3192 with zero diagonal and row sums 56. The condition η≤57+1/226 forces simple adjacency, rooted completion and η=56. A real symmetric matrix of the same order, diagonal and row sums with η≤57 also yields completion after nearest-integer rounding if the rounding error in operator norm is at most 1/3500.

We have no realization or positive global lower bound on Petersen copies. The last group uses the ten-vertex theorem of Vijayakumar. Study 518 proves a gap of 1/350 without tree enumeration. Study 519 improves this to 1/226 by testing 187 trees.

External input · G. R. Vijayakumar, Signed graphs represented by D∞, European Journal of Combinatorics 8 (1987), 103–112, Theorem 4.2. See the [signed graph survey, p. 10](https://bpb-us-w2.wpmucdn.com/sites.udel.edu/dist/d/5653/files/2019/07/SignedGraphsSurveyJuly09.pdf#page=10).

## 复核 · Reproduction

下载复现包并解压，在根目录执行 `sh replay-all.sh`。环境为 Lean 4.19.0、Python 3.12、NumPy 和常用 Linux 命令。先核验文件摘要，再逐篇比较 Lean 与程序输出，最后从二十份源码和附加证明重新生成联合文件并比较。用其他版本或平台时，日志格式可能有差异。

Extract proof.zip and run `sh replay-all.sh` at its root with Lean 4.19.0, Python 3.12, NumPy and standard Linux utilities. The replay checks digests, compares Lean and Python outputs for each paper, reassembles the joint source and compares the joint log. Log formatting may vary across platforms.

单篇共 68 个 Lean 命题。联合文件另有 5 个证明，涵盖整数行的平方和差、奇偶性、二元取值、移位行列式符号及分量计数。73 个命题均输出所依赖的公理。形式化范围限于源码中的命题与显式假设。图的重建、谱分解、外部定理和程序穷举的完备性仍需独立审查。各目录含双语正文、源码、程序、日志和独立复现包。PDF 单独提供。

There are 68 individual Lean statements and five further proofs on the row defect, parity, binary entries, the shifted determinant sign and component counts. All 73 include axiom reports. Only the statements with their explicit hypotheses in the code are formalized. Graph reconstruction, spectral arguments, external results and completeness of the Python enumeration require separate review. Each numbered folder includes bilingual Markdown, source, checks, logs and a standalone archive. PDFs are separate.

## 目录 · Index

| 编号 | 题目与正文 · Papers | Lean 命题数 |
|---:|---|---:|
| 501 | [用两行的负量抵消把短圈排除界推至 56.75 · Canceling two row deficits excludes short cycles up to 56.75](../../papers/501.md) | 4 |
| 502 | [缺口图的逐点平均度证书 · A pointwise mean-degree certificate for the gap graph](../../papers/502.md) | 3 |
| 503 | [一个五点整数向量排除四叶星 · A five-entry integer vector excludes induced four-leaf stars](../../papers/503.md) | 3 |
| 504 | [最低度点的非邻域必能分成两个大团 · Two large cliques in the nonneighborhood of a minimum-degree vertex](../../papers/504.md) | 3 |
| 505 | [由邻域度数和排除第三组中的冲突 · A degree-sum obstruction to conflicts in the third class](../../papers/505.md) | 3 |
| 506 | [非边补全的 56.21 谱判据 · The 56.21 spectral criterion for nonedge completion](../../papers/506.md) | 4 |
| 507 | [删去闭邻域后的 3192 点谱问题 · The 3192-vertex spectral problem after removing a closed neighborhood](../../papers/507.md) | 3 |
| 508 | [半正定端点的整数向量与十一维下界 · Integral inner products and a rank-eleven lower bound at the endpoint](../../papers/508.md) | 4 |
| 509 | [高秩分量的双坐标表示 · A two-coordinate representation for the high-rank components](../../papers/509.md) | 3 |
| 510 | [只差一个位置的打包矛盾与二分线图表示 · A one-place packing obstruction and a bipartite line graph representation](../../papers/510.md) | 4 |
| 511 | [端点特征空间与二分图的循环空间 · Endpoint eigenspaces and the cycle space of the bipartite graph](../../papers/511.md) | 3 |
| 512 | [非星分量的谱配对与有理迹消去 · Paired spectral slots and rational trace cancellation outside stars](../../papers/512.md) | 3 |
| 513 | [权重四十二迫使一个完全图分量 · Weight 42 forces a complete component](../../papers/513.md) | 3 |
| 514 | [从一个完全分量到相邻两层子集的覆盖 · From one complete component to a cover of consecutive subset levels](../../papers/514.md) | 3 |
| 515 | [三千一百九十二点模型的闭区间补全定理 · Completion at the closed spectral endpoint on 3192 vertices](../../papers/515.md) | 3 |
| 516 | [十阶主子矩阵的局部补全证书 · A local completion certificate using principal submatrices of order ten](../../papers/516.md) | 3 |
| 517 | [符号图连通主块的行列式界与缺顶分量 · Determinants of connected signed blocks and components after deletion](../../papers/517.md) | 4 |
| 518 | [十阶以内的负特征值间隙与解析界 · An analytic negative eigenvalue gap through order ten](../../papers/518.md) | 4 |
| 519 | [用同一棵生成树控制符号图的谱间隙 · A common spanning tree bound for the signed spectral gap](../../papers/519.md) | 4 |
| 520 | [整数矩阵的摩尔图补全与稳定舍入 · Moore completion of integral matrices and stable rounding](../../papers/520.md) | 4 |
