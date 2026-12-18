# 61　57 度摩尔图的分块平均与失配下界

**Averaging over blocks and mismatch bounds in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LXI · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/columnaverage/papers/Average_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/columnaverage/papers/Average_EN.pdf) · [Lean](AverageMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/columnaverage/Average_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图。在任意根的第二层，将每个分支分成 $b$ 块，每块 $d=56/b$ 点，且 $1<b<56$。当分支间的匹配不能把整块映成整块时，称该分支对失配。若 $s$ 支至少涉及一次失配，某支有 $g>0$ 个失配邻支，记 $q=\lfloor d/b\rfloor$，则

$$d(57-s)\le(g-1)\bigl(d^2-(2q+1)d+bq(q+1)\bigr).$$

Averaging over all vertices of a single split block sharpens the pointwise bound of Paper 60. The counts below refer to unordered pairs of branches in a hypothetical degree-57 Moore graph.

| 分块及假设 · Blocks and assumptions | 第 60 篇 · Earlier | 本篇下界 · Lower bound |
| --- | ---: | ---: |
| 两块 · Two | 14 | 23 |
| 四块 · Four | 23 | 27 |
| 七块，至少一支与所有其他分支相容 · Seven, with a compatible base | 36 | 40 |

| 证明 · Proof | Lean 4.19.0 |
| --- | --- |
| 分块代价 · Block cost | `Split.average`, `Split.loss_sum` |
| 同一支上逐列选正值 · Common positive branch | `Split.rectangle`, `Split.pos_each` |
| 孤立分支单射 · Injection | `Moore.localized` |
| 平均不等式与改进 · Main bounds | `Split.averaged_degree`, `Split.improved` |

独立程序复算六种块数的平方和、度数条件，并在霍夫曼–辛格尔顿图的 8,750 个基准分支生成实例上进行 378,000 次分块检验。这些下界未证明可以达到。

Independent checks cover the six arithmetic cases and 378,000 split-block tests on 8,750 transported partitions in the Hoffman–Singleton graph. Attainment is not claimed.

## 复现 · Reproduction

从解压后的 columnaverage 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted columnaverage directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Average_ZH.pdf
typst compile en.typ Average_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
