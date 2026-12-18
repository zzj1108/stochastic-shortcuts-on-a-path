# 91　四步紧交换的两个回归点

**Two returning vertices along four tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, XCI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-return/papers/Return_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/exchange-return/papers/Return_EN.pdf) · [Lean](ReturnMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/exchange-return/Return_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图中，四步不立即折返的紧交换恰有两个点在首步被删除、末步被加回。其中一个在中间重现，另一个只在首尾出现。

In a hypothetical degree-57 Moore graph, exactly two points deleted at the first step return at the last step of a four-step tight walk without immediate reversal. One recurs midway and the other appears only at the ends.

两种成员模式分别为 10101 和 10001，各出现一次。结论以存在这条路径为前提。

Lean 4.19.0 · `Trade.Four.floor91`, `Trade.Four.return91`. The script checks 41,160 walks from a fixed base of the smaller graph.

## 复现 · Reproduction

从解压后的 exchange-return 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted exchange-return directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Return_ZH.pdf
typst compile en.typ Return_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
