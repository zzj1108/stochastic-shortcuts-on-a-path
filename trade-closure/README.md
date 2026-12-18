# 81　紧交换的公共邻点闭包

**Closure under common neighbors in tight exchanges**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-closure/papers/Closure_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-closure/papers/Closure_EN.pdf) · [Lean](ClosureMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-closure/Closure_Lean4.zip) · [复算](checks/check.py)

设想一张 57 度摩尔图。在两次紧交换中，同时新增的任意两点，其唯一公共邻点必在两次交换中都被删去。这个结论也适用于没有共同端点的两次交换。

In a hypothetical degree-57 Moore graph the unique common neighbor of two points added in both of two tight exchanges must be deleted in both. The exchanges need not share an endpoint.

两次交换不必具有共同端点。反向操作可将闭包条件用于其他两个差集。

Lean 4.19.0 · `Trade.forced81`, `Trade.closure81`, `Trade.pencil81`. The check compares 1500 oriented exchanges in the smaller graph.

## 复现 · Reproduction

从解压后的 trade-closure 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-closure directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Closure_ZH.pdf
typst compile en.typ Closure_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
