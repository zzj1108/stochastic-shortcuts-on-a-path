# 116　三基线共点条件的七元域表达

**A seven-element coordinate test for three bases**

Zijia Zhang · Stochastic Shortcuts on a Path, CXVI · 19 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/compatibility-chart/papers/Chart_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/compatibility-chart/papers/Chart_EN.pdf) · [Lean](ChartMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/compatibility-chart/Chart_Lean4.zip) · [复算](checks/check.py)

选取三条不共点基线，给出将共点定理写成七元域方程所需的局部坐标条件。该条件是明确的附加假设。

For three nonconcurrent bases we give local coordinate conditions turning concurrence into equations over the field of seven elements. The chart is an explicit additional hypothesis.

Lean 4.19.0 · `Trade.test116`.

## 复现 · Reproduction

从解压后的 compatibility-chart 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted compatibility-chart directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Chart_ZH.pdf
typst compile en.typ Chart_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
