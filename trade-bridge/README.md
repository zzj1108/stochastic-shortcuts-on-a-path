# 90　紧交换森林的分量规模上界

**A size bound for components of the tight exchange forest**

Zijia Zhang · Stochastic Shortcuts on a Path, XC · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-bridge/papers/Bridge_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-bridge/papers/Bridge_EN.pdf) · [Lean](BridgeMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-bridge/Bridge_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度摩尔图。以其中的 400 点独立集为顶点，每次交换 57 点时连边。该图的每个连通分量至多含 763 个独立集。

For a hypothetical degree-57 Moore graph, join two independent 400-sets when one adds 57 points to the other while deleting as many. Each connected component of this exchange graph contains at most 763 sets.

任意对紧邻关系封闭且连通的有限独立集族至多有 763 项。上界针对一个分量，不限制分量总数。达到上界的例子尚未构造。

Lean 4.19.0 · `Trade.layers90`, `Trade.radius90`, `Trade.center90`, `Trade.component90`. The full bound is verified under the graph, closure and connectivity hypotheses.

## 复现 · Reproduction

从解压后的 trade-bridge 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-bridge directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Bridge_ZH.pdf
typst compile en.typ Bridge_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
