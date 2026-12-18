# 95　两步延伸迫使所有紧邻集共同删除一点

**A two-step extension forces a common deletion**

Zijia Zhang · Stochastic Shortcuts on a Path, XCV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-gates/papers/Gates_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-gates/papers/Gates_EN.pdf) · [Lean](GatesMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-gates/Gates_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，若从一个 400 点独立集出发能作两步不立即折返的紧交换，则它的全部紧邻集至多有 57 个。此前的 57 上界只计入可继续延伸的方向。

If two tight steps without immediate reversal start at an independent 400-set in a hypothetical degree-57 Moore graph, it has at most 57 tight neighbors in total. The earlier bound of 57 counted extendible directions only.

有两步不立即折返游走时，总度数从 363 降到 57。度数至少为 58 的顶点只能位于星形分量中心。

Lean 4.19.0 · `Trade.allDelete95`, `Trade.degree95`, `Trade.twoLayer95`.

## 复现 · Reproduction

从解压后的 exchange-gates 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-gates directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Gates_ZH.pdf
typst compile en.typ Gates_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
