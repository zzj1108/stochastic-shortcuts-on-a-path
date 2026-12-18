# 71　异号邻点与 32 对失配的排除

**Opposite signs on adjacent vertices exclude 32 failed matchings**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/oppositeentries/papers/Opposite_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/oppositeentries/papers/Opposite_EN.pdf) · [Lean](OppositeMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/oppositeentries/Opposite_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图。将每个第二层分支等分成两块时，至少有 33 对分支之间的匹配不能保持分块。证明利用失配矩阵同一列中相邻顶点上的异号值。

For any root of a hypothetical degree-57 Moore graph, bisecting each second-layer branch forces at least 33 failed matchings. We use adjacent vertices with opposite signs in a column of the discrepancy matrix.

每条失配边至少有一个端点满足 $54 \le  (s-3)g$，其中 $s$ 是非孤立分支数，$g$ 是该端点的度。这排除了第 70 篇留下的 16 个非孤立分支均为 4 度的情形。下界是否可达尚未确定。

Lean 4.19.0 · `Split.axis`, `Split.half`, `Split.opposite_bound`, `Split.edge_choice`, `Split.thirty_three`. Independent checks cover 84,120 oriented witnesses in 300 selected degree-seven systems. No realization at degree 57 is claimed.

## 复现 · Reproduction

从解压后的 oppositeentries 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted oppositeentries directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Opposite_ZH.pdf
typst compile en.typ Opposite_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
