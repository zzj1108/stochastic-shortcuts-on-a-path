# 130　无坐标的四十九线界与 441 分量界

**A coordinate-free 49-line bound and the 441 component bound**

Zijia Zhang · Stochastic Shortcuts on a Path, CXXX · 19 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/incidence-reduction/papers/Reduction_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/incidence-reduction/papers/Reduction_EN.pdf) · [Lean](ReductionMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/incidence-reduction/Reduction_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，400 点独立集的紧交换图每个连通分量至多含 441 个成员。证明排除了五十条满基线同时出现的可能，完全移除了第 120 篇用于 441 上界的坐标条件。

In a hypothetical degree-57 Moore graph every component of the tight exchange graph of independent 400-sets has at most 441 members. Excluding fifty full bases removes the chart hypothesis previously needed for the 441 bound in Paper 120.

Lean 4.19.0 · `Trade.clean130`, `Trade.bundle130`, `Trade.swapAll130`, `Trade.cap130`, `Trade.component130`.

## 复现 · Reproduction

从解压后的 incidence-reduction 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted incidence-reduction directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Reduction_ZH.pdf
typst compile en.typ Reduction_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
