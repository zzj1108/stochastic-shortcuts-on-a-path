# 99　从局部补块到第 57 个紧邻集

**From a local block to a 57th tight neighbor**

Zijia Zhang · Stochastic Shortcuts on a Path, XCIX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-packinglimit/papers/PackingLimit_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-packinglimit/papers/PackingLimit_EN.pdf) · [Lean](PackingLimitMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-packinglimit/PackingLimit_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度摩尔图。若一个 400 点独立集有 56 个不同紧邻集都删除同一点，则必有唯一的第 57 个紧邻集删除该点。证明在整个母图上恢复缺失集合的指示函数。

In a hypothetical degree-57 Moore graph, if 56 distinct tight neighbors of an independent 400-set delete the same point, there is a unique 57th neighbor deleting it. We recover its indicator on the whole ambient graph.

若 56 个不同紧邻集删除基点集的同一点，则可在整个母图上唯一补出第 57 个。存在性由 Lean 直接验证，唯一性由第 89 篇的上界推出。

Lean 4.19.0 · `Trade.Family97.le99`, `Trade.Family97.res99`, `Trade.Family97.complete99`. The smaller-model script reconstructs 10,500 omitted sets.

## 复现 · Reproduction

从解压后的 exchange-packinglimit 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-packinglimit directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ PackingLimit_ZH.pdf
typst compile en.typ PackingLimit_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
