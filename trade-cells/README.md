# 82　三步紧交换的外侧交数

**Outer differences along three tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-cells/papers/Cells_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-cells/papers/Cells_EN.pdf) · [Lean](CellsMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-cells/Cells_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，连续三次紧交换且不立即折返时，第一次删去与最后一次新增的部分恰交于一点。方向相反的交数介于六和七之间。

For three tight exchanges without immediate reversal in a hypothetical degree-57 Moore graph, the first deletion meets the final addition in exactly one vertex. The opposite intersection has size six or seven.

设四个集合依次为 A、B、C、D。第一个删除集和最后一个新增集共有一点。反向的交数将在下一步用母图邻接继续限制。

Lean 4.19.0 · `Trade.balance82`, `Three.tables`, `Three.cells`. The degree-seven test checks the balance identity on 294,000 walks.

## 复现 · Reproduction

从解压后的 trade-cells 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-cells directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Cells_ZH.pdf
typst compile en.typ Cells_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
