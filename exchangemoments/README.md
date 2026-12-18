# 73　极值独立集的交换矩

**Exchange moments of extremal independent sets**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchangemoments/papers/Exchange_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchangemoments/papers/Exchange_EN.pdf) · [Lean](ExchangeMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchangemoments/Exchange_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度摩尔图。对其中两个 400 点独立集，外部顶点上偏离一次覆盖的平方和仅取决于交换距离。距离为 57 时，新增点构成外部诱导图的完美码。

For two independent sets of size 400 in a hypothetical degree-57 Moore graph, the squared error of single coverage depends only on the exchange distance. At distance 57 the added vertices form a perfect code in the exterior graph.

误差为 (n−57)(n−50)。第 65 篇排除了距离 50。这里的完美码指外部诱导图中每个闭邻域恰含一个码点。

Lean 4.19.0 · `Trade.variance`, `Trade.perfect`. The degree-seven check covers 10,000 ordered pairs. Existence at degree 57 is conditional.

## 复现 · Reproduction

从解压后的 exchangemoments 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchangemoments directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Exchange_ZH.pdf
typst compile en.typ Exchange_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
