# 78　紧交换图中的距离转移表

**Distance transitions along tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXVIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/controlsets/papers/Control_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/controlsets/papers/Control_EN.pdf) · [Lean](ControlMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/controlsets/Control_Lean4.zip) · [复算](checks/check.py)

假定存在 57 度摩尔图。固定一个 400 点独立集作为参照，连续作 57 点紧交换时，新增点数只能在六个数值之间逐级移动。

Assume a degree-57 Moore graph exists. Starting at a fixed independent 400-set, successive tight exchanges of 57 points can move the number of additions relative to the start only between consecutive entries of a six-value list.

从基点出发，距离只能在 0、57、105、147、180、207 中相邻两项之间转移。这些条件不保证相应的边存在。

Lean 4.19.0 · `Trade.row105`, `Trade.row147`, `Trade.row180`, `Trade.row207`. The first two rows use the definition and Paper 74.

## 复现 · Reproduction

从解压后的 controlsets 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted controlsets directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Control_ZH.pdf
typst compile en.typ Control_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
