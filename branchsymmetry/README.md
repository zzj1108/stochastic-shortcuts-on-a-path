# 58　57 度摩尔图的不变子空间与迹整除条件

**Invariant subspaces and trace divisibility in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LVIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchsymmetry/papers/Symmetry_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchsymmetry/papers/Symmetry_EN.pdf) · [Lean](SymmetryMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/branchsymmetry/Symmetry_Lean4.zip) · [复算](checks/check.py)

若 57 度直径二摩尔图存在，设顶点分成 $r$ 个非空独立集，同一类内的顶点在每一类中都有相同的邻点数，则 $r\equiv 10\pmod{15}$。不要求各类等大。文中将经典商矩阵谱公式写成有理投影的迹条件，并说明十个等大独立类时商矩阵为何只能有一种形式。

In a hypothetical degree-57 Moore graph of diameter two, an equitable partition into $r$ independent cells requires $r\equiv 10\pmod{15}$. Cell sizes may differ. The proof recasts classical quotient multiplicities as traces of rational projections. For ten equal independent cells the quotient is unique up to relabeling.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 游走等式与投影 · Walk equation and projections | `Moore.walk_equation`, `matrix_proj_trace`, `Moore.spectral_split` |
| 840 的倍数 · Multiple of 840 | `Moore.trace_test` |
| 类内平均与迹 · Cell averaging and traces | `Cells.commute`, `Cells.criterion`, `Cells.count_cells` |
| 独立类数 · Number of independent cells | `Cells.independent_cells`, `Cells.color_count` |

十类商矩阵的推导为纸面证明。程序枚举彼得森图的全部 115,975 个划分，检查霍夫曼–辛格尔顿图的 51 个划分，并在 57 度下复核重数与商矩阵等式。通过检验并不保证存在相应的图。

The ten-cell quotient is derived in the manuscript. Independent checks enumerate all 115,975 Petersen graph partitions, test 51 Hoffman–Singleton partitions and verify degree-57 multiplicity and quotient identities. Arithmetic feasibility alone does not imply that the graph exists.

## 复现 · Reproduction

从解压后的 branchsymmetry 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted branchsymmetry directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Symmetry_ZH.pdf
typst compile en.typ Symmetry_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
