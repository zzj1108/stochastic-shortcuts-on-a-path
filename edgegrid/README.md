# 53　摩尔图的边根方阵与单行恢复

**Edge-rooted grids and recovery of a missing row in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/edgegrid/papers/Grid_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/edgegrid/papers/Grid_EN.pdf) · [Lean](GridMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/edgegrid/Grid_Lean4.zip) · [复算](checks/check.py)

在直径二、度数为 $k\ge 3$ 的摩尔图中，固定一条有向边。与两端都不相邻的顶点组成 $(k-1)\times(k-1)$ 方阵。坐标已知时，擦去一行后，任选一个保留行作为源行，仅由该行在剩余方阵内的两步可达性就能恢复所有被擦去的格间边。

每个源格的二值表排除源行、擦去行与源列。唯一全 1 列给出它在擦去行中的邻点列标。所有零格与源格一起给出该邻点的完整格间邻集。如果 57 度摩尔图存在，56 张这样的表便能恢复 3,080 条格间边。

For a diameter-two Moore graph of degree $k\ge 3$, fix an oriented edge and retain the coordinates of the associated grid. After a row erasure, two-step reachability from one surviving row determines all erased grid edges. For each source, the unique all-one column identifies its erased neighbor. The zeros together with the source give that neighbor's full grid neighborhood. The result assumes a valid original grid and does not decide degree-57 existence.

| 证明内容 · Result | Lean 4.19.0 · `Shortcuts.Horizon.EdgeGrid` |
| --- | --- |
| 方阵与匹配 · Coordinates and matchings | `pair_to_cell`, `cell_to_pair`, `row_derangement` |
| 格间路线 · Grid routes | `cross_route`, `column_gap` |
| 恢复判据 · Recovery | `recover_row`, `one_miss`, `hidden_star` |

逐源判据与行间匹配已形式化。整行恢复由逐源应用得到。程序穷举彼得森图和霍夫曼–辛格尔顿图的有向根边、擦去行与保留源行，分别核对 60 及 10,500 次整行恢复。

Lean verifies the per-source rule and the row matchings. Full-row recovery follows by applying the rule across the chosen row. The independent checker exhausts all oriented root edges, erased rows and surviving source rows in the Petersen and Hoffman–Singleton graphs, yielding 60 and 10,500 full-row comparisons respectively.


## 复现 · Reproduction

从解压后的 edgegrid 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted edgegrid directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Grid_ZH.pdf
typst compile en.typ Grid_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
