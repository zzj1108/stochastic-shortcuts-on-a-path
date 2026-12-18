# 100　紧交换森林的 457 上界与中心度数缺口

**A 457 bound and a gap in central degrees**

Zijia Zhang · Stochastic Shortcuts on a Path, C · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-hundred/papers/Hundred_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-hundred/papers/Hundred_EN.pdf) · [Lean](HundredMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-hundred/Hundred_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，以 400 点独立集为顶点，每次交换 57 点时连边。每个连通分量至多含 457 个独立集。超过 441 个成员时，分量中必有度数为 57 的顶点。

Join independent 400-sets of a hypothetical degree-57 Moore graph when one replaces 57 points of the other. Every component contains at most 457 sets. A component larger than 441 must have a vertex of degree 57.

每个紧交换分量至多 457 个独立集。若超过 441 个，则必有一个顶点的紧交换度数为 57。未证明等号可达，也未断言母图存在。

Lean 4.19.0 · `Trade.gap100`, `Trade.layers100`, `Trade.radius100`, `Trade.component100`. The bound is for one connected component.

## 复现 · Reproduction

从解压后的 exchange-hundred 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-hundred directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Hundred_ZH.pdf
typst compile en.typ Hundred_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
