# 97　共同删除点邻域中的八点块

**Eight-point blocks around a common deletion**

Zijia Zhang · Stochastic Shortcuts on a Path, XCVII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-branch/papers/Branch_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-branch/papers/Branch_EN.pdf) · [Lean](BranchMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-branch/Branch_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，若一族紧邻集都删去基准独立集的同一点，则这族集合在该点的邻域内给出八点块。任意两块恰交于一点，每块上的出现次数之和都相同。

In a hypothetical degree-57 Moore graph a family of tight neighbors deleting a common point cuts out blocks of eight in its neighborhood. Any two blocks meet once and the sum of multiplicities is constant on every block.

在共同删除点的 57 个邻点上，总次数为 8t，每个八点块上的次数和为 t+7，单点次数至多八。

Lean 4.19.0 · `Trade.meet97`, `Family97.row`, `Family97.mass`, `Family97.cap`.

## 复现 · Reproduction

从解压后的 exchange-branch 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-branch directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Branch_ZH.pdf
typst compile en.typ Branch_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
