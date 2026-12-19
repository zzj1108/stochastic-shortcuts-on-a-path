# 120　坐标条件下的 408 与 441 两层上界

**Bounds of 408 and 441 under a coordinate hypothesis**

Zijia Zhang · Stochastic Shortcuts on a Path, CXX · 19 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/compatibility-finalbound/papers/FinalBound_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/compatibility-finalbound/papers/FinalBound_EN.pdf) · [Lean](FinalBoundMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/compatibility-finalbound/FinalBound_Lean4.zip) · [复算](checks/check.py)

在明确的局部坐标假设下，中心有 57 个紧邻集时，半径二分量至多有 408 个成员。所有满足相应假设的紧交换连通分量至多有 441 个成员。

Under a local chart hypothesis a radius-two component with 57 neighbors at its center has at most 408 members. The corresponding bound for general connected tight-exchange components is 441.

Lean 4.19.0 · `Trade.recover120`, `Trade.layers120`, `Trade.radius120`, `Trade.component120`.

## 复现 · Reproduction

从解压后的 compatibility-finalbound 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted compatibility-finalbound directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ FinalBound_ZH.pdf
typst compile en.typ FinalBound_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
