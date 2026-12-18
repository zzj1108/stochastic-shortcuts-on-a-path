# 88　四步路径内侧顶点的度数界

**Degree bounds at the inner vertices of a four-step path**

Zijia Zhang · Stochastic Shortcuts on a Path, LXXXVIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-links/papers/Links_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/trade-links/papers/Links_EN.pdf) · [Lean](LinksMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/trade-links/Links_Lean4.zip) · [复算](checks/check.py)

在假设的 57 度摩尔图的紧交换森林中，四步路径上紧靠中心的两个顶点各自至多有八个邻集。这一上界包括通向中心的那一步。

In the tight exchange forest of a hypothetical degree-57 Moore graph, each of the two vertices immediately beside the center of a four-step path has degree at most eight. The edge toward the center is included.

若 B、C、D、E 依次构成三步路径，则从 B 出发除 C 外至多还有七个紧邻集。固定重复点的论证需要另一侧的两步。

Lean 4.19.0 · `Trade.common88`, `Trade.inner88`. The degree bound concerns vertices adjacent to the center along a four-step path.

## 复现 · Reproduction

从解压后的 trade-links 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted trade-links directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Links_ZH.pdf
typst compile en.typ Links_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
