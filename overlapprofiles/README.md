# 65　57 度摩尔图中 400 点独立集的交集间隙

**An intersection gap for 400-cocliques in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LXV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/overlapprofiles/papers/Overlap_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/overlapprofiles/papers/Overlap_EN.pdf) · [Lean](OverlapMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/overlapprofiles/Overlap_Lean4.zip) · [复算](checks/check.py)

若 57 度直径二摩尔图存在两个不同的 400 点独立集 $S,T$，则它们的公共点数 **至多为 300 或恰为 343**。第 56 篇给出上界 343，这里再排除 301 至 342 的全部整数。

令 $C=T\setminus S$，$m=|C|$，对并集外的点 $z$ 记 $d_z=|N(z)\cap C|$。邻点数的一阶、二阶矩给出

$$
\sum_{z\notin S\cup T}(d_z-1)(d_z-2)=(m-57)(m-100)\ge 0.
$$

当交集有 300 个点时，每个 $d_z$ 只能取 1 或 2。对任意交集大小，$S\cup T$ 都不含第三个 400 点独立集，且 $S\triangle T$ 诱导连通子图。本文未证明所设图或端点情形存在。

Two distinct 400-vertex cocliques in a degree-57 diameter-two Moore graph would overlap in **at most 300 or exactly 343 vertices**. At overlap 300 every vertex outside the union has one or two neighbors in each difference. For every overlap size the union contains no third size-400 coclique, and the symmetric difference induces a connected graph. The results are conditional and do not establish attainment.

| 结果 · Result | Lean 4.19.0 · Shortcuts.Horizon.Overlap |
| --- | --- |
| 外部邻点数 · Outside counts | `outer_first`, `outer_second` |
| 交集间隙与端点 · Gap and endpoint | `overlap_gap`, `at_300` |
| 混合矩与平方和 · Mixed moment and squares | `outer_mixed`, `weighted_square`, `nested_size` |
| 排除第三个独立集 · No third coclique | `union_rigid` |
| 排除非平凡分拆 · No nontrivial split | `no_split` |

交于 300 点时的五类邻点数表及反链结论为书面推论。独立程序核对端点表、代数恒等式，并在彼得森图与霍夫曼–辛格尔顿图中分别检验 10 对和 4950 对相应独立集。

The five-class table at overlap 300 and the antichain statement are written corollaries. Independent checks cover the table, algebraic identities and all 10 and 4,950 analogous pairs of cocliques in the Petersen and Hoffman–Singleton graphs, respectively.

## 复现 · Reproduction

从解压后的 overlapprofiles 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted overlapprofiles directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Overlap_ZH.pdf
typst compile en.typ Overlap_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
