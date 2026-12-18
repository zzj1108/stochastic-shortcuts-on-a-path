# 69　失配图中的叶点、计数与等号结构

**Leaves, edge counts and equality in the graph of failed matchings**

Zijia Zhang · Stochastic Shortcuts on a Path, LXIX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/blockbalance/papers/Balance_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/blockbalance/papers/Balance_EN.pdf) · [Lean](BalanceMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/blockbalance/Balance_Lean4.zip) · [复算](checks/check.py)

若存在 57 度直径二摩尔图，固定任意根及各支的非平凡等分块。记失配图的非孤立点数为 $s$、边数为 $e$。则 $2s\leq 3e$，取等当且仅当所有非平凡分量都是三顶点路径。当 $s=57$ 时至少失配 38 对，取等需要 19 条互不相交的三顶点路径。当 $s<57$ 时还有 $e\geq s$。

In a hypothetical degree-57 Moore graph, the graph of failed matchings has no isolated edge. If the graph contains leaves at two distinct centers, no center has more than $d-1$ leaves for block size $d$. Discrepancy matrices on any two leaf edges agree up to transposition and relabeling. Leaves with a common center induce identical partitions on it.

| 证明内容 · Result | Lean 4.19.0 |
| --- | --- |
| 排除孤立边 · No isolated edge | `Split.no_isolated` |
| 边数和等号结构 · Bound and equality | `Split.lower`, `Split.equality`, `Split.full_support`, `Split.rooted_leaf_bound` |
| 叶边矩阵关系 · Leaf rectangles | `Split.leaf_identity`, `Split.leaf_relabel`, `Split.leaf_weights` |
| 共同中心及叶点上限 · Common center and leaf limit | `Split.common_center`, `Split.common_row`, `Split.leaf_limit` |

本篇另作书面推导。当 $s=57,d=2$ 时至少失配 43 对。若存在两个不同中心，任一叶边上被分散的源块恰好落入两个目标块。等号能否实现尚未确定。

The 43-edge bound for $s=57,d=2$ and the two-target-block corollary are written arguments in this manuscript. Independent tests include all 31,883 labeled six-vertex graphs without isolated edges and 12,600 marked-leaf assignments at one root of the Hoffman–Singleton graph.

## 复现 · Reproduction

从解压后的 blockbalance 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted blockbalance directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Balance_ZH.pdf
typst compile en.typ Balance_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
