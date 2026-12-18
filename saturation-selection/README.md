# 107　第二次紧交换的逐纤维选点

**One selection per other fiber in a second exchange**

Zijia Zhang · Stochastic Shortcuts on a Path, CVII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/saturation-selection/papers/Selection_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/saturation-selection/papers/Selection_EN.pdf) · [Lean](SelectionMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/saturation-selection/Selection_Lean4.zip) · [复算](checks/check.py)

若第二次紧交换放回共同删点，则它从其余 56 条线的纤维中各选一点。所有选点的平面邻点都落在第一条线上。

A second tight exchange restoring the common deletion selects one vertex from each of the other 56 fibers. All selected vertices have their plane neighbors on the first line.

Lean 4.19.0 · `Trade.pick107`, `Trade.base107`, `Trade.exhaust107`.

## 复现 · Reproduction

从解压后的 saturation-selection 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted saturation-selection directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Selection_ZH.pdf
typst compile en.typ Selection_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
