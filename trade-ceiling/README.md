# 89　从中心还能继续延伸的紧交换

**Tight neighbors admitting a further step**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXIX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-ceiling/papers/Ceiling_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-ceiling/papers/Ceiling_EN.pdf) · [Lean](CeilingMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-ceiling/Ceiling_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，从任一 400 点独立集出发，至多有 57 个紧邻集允许继续走第二步而不立即返回。证明先固定一个被删除的点，再对它的邻点计数。

From any independent 400-set in a hypothetical degree-57 Moore graph, at most 57 tight neighbors allow a second step without immediate reversal. We first fix a deleted point and count incidences at its neighbors.

所有能继续走第二步的紧邻集都删除某个共同点。据此用 57 个母图邻点双计，得到上界 57。该界不包括不能继续延伸的方向。

Lean 4.19.0 · `Trade.deletion89`, `Trade.arms89`. The numerical check tests fixed deletions only.

## 复现 · Reproduction

从解压后的 trade-ceiling 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-ceiling directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Ceiling_ZH.pdf
typst compile en.typ Ceiling_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
