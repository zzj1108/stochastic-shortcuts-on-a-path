# 80　紧交换森林的分支上界

**Branching bounds for the tight exchange forest**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/synthesisbounds/papers/Synthesis_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/synthesisbounds/papers/Synthesis_EN.pdf) · [Lean](SynthesisMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/synthesisbounds/Synthesis_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，每个 400 点独立集至多有 400 个紧邻集。如果从它出发存在不立即折返的两步紧交换，则至多有 363 个。

Every independent 400-set of a hypothetical degree-57 Moore graph has at most 400 tight neighbors. The bound drops to 363 if a two-step tight walk without immediate reversal starts there.

Lean 证明度数上界 400 及有两步见证时的 363。结合第 79 篇，树中心计数给出每个分量至多 262,814 个顶点，后者为正文推论。未断言能达到这些上界。

Lean 4.19.0 · `Trade.moments80`, `Trade.degree80`, `Trade.branching80`. The component size estimate is a separate tree-counting corollary in the paper.

## 复现 · Reproduction

从解压后的 synthesisbounds 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted synthesisbounds directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Synthesis_ZH.pdf
typst compile en.typ Synthesis_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
