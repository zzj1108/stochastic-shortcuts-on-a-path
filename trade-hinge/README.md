# 83　沿紧交换追踪母图邻点

**Tracking ambient neighbors along tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-hinge/papers/Hinge_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-hinge/papers/Hinge_EN.pdf) · [Lean](HingeMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-hinge/Hinge_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，只要一个顶点在紧交换前后都处于独立集外，它在集内的八个邻点恰好换掉一个。沿多步交换累积这个变化量，可以限制首尾重合的顶点数。

In a hypothetical degree-57 Moore graph a vertex outside both ends of a tight exchange replaces exactly one of its eight neighbors in the set. Accumulating these changes limits how many vertices can recur at the ends of a walk.

两个不同顶点若都只出现在首尾，且中间有 k 步，则第一个新增集与最后一个删去集的交数至少为 15−2k。

Lean 4.19.0 · `Trade.change83`, `Trade.loss83`, `Trade.collision83`, `Trade.overlap83`. Iterating the local bound gives the stated table.

## 复现 · Reproduction

从解压后的 trade-hinge 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-hinge directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Hinge_ZH.pdf
typst compile en.typ Hinge_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
