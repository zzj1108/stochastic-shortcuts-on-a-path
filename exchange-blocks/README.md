# 96　紧交换图中高度数顶点不能相邻

**High-degree vertices cannot be adjacent in the tight exchange graph**

Zijia Zhang · Stochastic Shortcuts on a Path, XCVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-blocks/papers/Blocks_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-blocks/papers/Blocks_EN.pdf) · [Lean](BlocksMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-blocks/Blocks_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图的紧交换图中，每条边至少有一个端点的度数不超过八。所以度数至少为九的顶点组成独立集。

In the tight exchange graph of a hypothetical degree-57 Moore graph, every edge has an endpoint of degree at most eight. Vertices of degree at least nine therefore form an independent set.

任意紧边至少一端度数至多八。结合第 95 篇可推得直径三分量至多 65 个顶点。

Lean 4.19.0 · `Trade.pair96`, `Trade.edge96`. The diameter-three count is a tree corollary.

## 复现 · Reproduction

从解压后的 exchange-blocks 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-blocks directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Blocks_ZH.pdf
typst compile en.typ Blocks_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
