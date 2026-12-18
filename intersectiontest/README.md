# 75　紧交换图的二分性与距离余数

**Bipartition and distance residues in the tight exchange graph**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/intersectiontest/papers/Spectrum_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/intersectiontest/papers/Spectrum_EN.pdf) · [Lean](SpectrumMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/intersectiontest/Spectrum_Lean4.zip) · [复算](checks/check.py)

以假设的 57 度摩尔图中的 400 点独立集为顶点，交换 57 点时连边。这个图是二分图。每个连通分量内，两集的交换距离模 15 决定连接它们的所有游走的奇偶性。

Join independent 400-sets of a hypothetical degree-57 Moore graph when they differ by 57 additions. The resulting graph is bipartite. Within a component, exchange distance modulo 15 determines the parity of every connecting walk.

同一分量内，偶数步的交换距离是 15 的倍数，奇数步则模 15 余 12。未断言连通性。

Lean 4.19.0 · `Trade.parity75`, `Trade.color75`, `Trade.closed75`. The check runs breadth-first search from all 100 bases of the smaller model.

## 复现 · Reproduction

从解压后的 intersectiontest 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted intersectiontest directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Spectrum_ZH.pdf
typst compile en.typ Spectrum_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
