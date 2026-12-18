# 37　三条随机捷径之间的严格概率转移不等式

**Strict probability transfers between stochastic shortcuts**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXVII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/transfer/papers/Transfer_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/transfer/papers/Transfer_EN.pdf) · [Lean](TransferMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/transfer/Transfer_Lean4.zip) · [复算](checks/check.py)

设 $0<d\le y\le x$，$x+y\le1$，第三条边的开通概率 $0\le z\le1/10$。把 $d$ 从较小的概率转给较大的概率，允许重新优化全部端点，最优平均距离至少下降 $d(x-y+d)/1000$。该结论也适用于起点 $x=y$。

At fixed $x+y\le1$ and $0\le z\le1/10$, the optimized distance strictly decreases with the absolute difference of the first two rates. The proof compares two labelings and permits a discontinuous change of minimizing layout.

Lean 4.19.0 · `Transfer37.anchor_compare` · `Transfer37.curvature` · `Transfer37.transfer`

## 复现 · Reproduction

从解压后的 transfer 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted transfer directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Transfer_ZH.pdf
typst compile en.typ Transfer_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
