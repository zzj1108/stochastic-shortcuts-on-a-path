# 43　单位捷径的距离收益与直径二图的刻画

**Distance gains from unit shortcuts characterize diameter at most two**

Zijia Zhang · Stochastic Shortcuts on a Path, XLIII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/response/papers/Response_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/response/papers/Response_EN.pdf) · [Lean](ResponseMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/response/Response_Lean4.zip) · [复算](checks/check.py)

把一条非边补成单位边，考察全部有序点对的最短距离之和下降多少。对有限连通简单无向图，每条缺边的收益都等于 2，当且仅当图的直径至多为 2。

In a connected finite simple graph, every missing edge has ordered distance gain exactly two if and only if the diameter is at most two. In that regime the expected improvement from distinct chords depends only on their marginal sum.

Lean 4.19.0 · `Horizon.sharp` · `Horizon.characterize`

## 复现 · Reproduction

从解压后的 response 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted response directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Response_ZH.pdf
typst compile en.typ Response_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
