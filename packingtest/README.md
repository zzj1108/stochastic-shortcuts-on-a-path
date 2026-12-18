# 76　紧交换的配对界与四环排除

**A matching bound excludes four-cycles of tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXVI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/packingtest/papers/Packing_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/packingtest/papers/Packing_EN.pdf) · [Lean](PackingMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/packingtest/Packing_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，两个不同的 400 点独立集至多有一个共同的紧邻集。因此紧交换图没有四环。关键是两次交换的新增部分之间存在逐点配对。

Two distinct independent 400-sets of a hypothetical degree-57 Moore graph have at most one common tight neighbor. Thus the tight exchange graph has no four-cycle. The key is a matching between two sets of additions.

两组新增部分各有 57 点，重合一点，其余部分之间构成 56 条匹配边。独立集对两组的交数之和至多 58，四环却要求 98。

Lean 4.19.0 · `Trade.matching76`, `Trade.unique76`. The smaller graph permits four-cycles.

## 复现 · Reproduction

从解压后的 packingtest 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted packingtest directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Packing_ZH.pdf
typst compile en.typ Packing_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
