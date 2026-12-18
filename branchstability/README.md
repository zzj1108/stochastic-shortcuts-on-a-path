# 70　57 度摩尔图失配分支对的端点度数与统一下界

**Endpoint degrees and lower bounds for failed matchings in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LXX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchstability/papers/Stability_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchstability/papers/Stability_EN.pdf) · [Lean](StabilityMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/branchstability/Stability_Lean4.zip) · [复算](checks/check.py)

在假设存在的 57 度直径二摩尔图中，固定任意根。把第二层的 57 个分支分别等分成 $b$ 块。以分支为顶点，若两支间的完美匹配不保持分块，就加入一条失配边。记总边数为 $e$，非孤立分支数为 $s$。每条边 $ac$ 的两个端点度数满足

$$55+g_a+g_c\le 2e.$$

In a hypothetical degree-57 Moore graph, the identity $ADA=-56D$ for the partition commutator gives an endpoint inequality for every failed matching. We combine it with averaging, support and leaf bounds from Papers 61, 63, 68 and 69. Each unordered pair counts only once.

| 每支块数 · Blocks | 2 | 4 | 7 | 8 | 14 | 28 |
| --- | ---: | ---: | ---: | ---: | ---: | ---: |
| 每块点数 · Size | 28 | 14 | 8 | 7 | 4 | 2 |
| 第 60 篇 · Earlier bound | 14 | 23 | 29 | 29 | 29 | 29 |
| 本篇一般下界 · General | 32 | 34 | 38 | 38 | 38 | 43 |
| 有孤立支 · If $s<57$ | 32 | 34 | 40 | 45 | 54 | 56 |

- 两块且恰好失配 32 对时，必须恰有 16 个非孤立分支，度数均为 4。
- 四块且恰好失配 34 对时，必须恰有 11 个非孤立分支，其中九支度为 6，另外两支度为 7 且两者之间的匹配相容。

For two blocks, equality at 32 forces a 4-regular graph on the 16 nonisolated branches. For four blocks, equality at 34 forces nine degrees of six and two degrees of seven. The two degree-seven branches cannot be joined by a failed matching. Neither equality nor existence is asserted.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 端点不等式 · Endpoint bound | `Split.sandwich70`, `Split.endpoint70` |
| 两点块与叶点 · Blocks of size two | `Split.pair_blocks70` |
| 十五支排除 · Exclusion at 15 | `Split.high70`, `Split.tight70` |
| 统一下界与等号 · Bounds and equality | `Split.rooted70`, `Split.degree32`, `Split.degree34` |

独立程序在 7 度霍夫曼–辛格尔顿图的 300 组分块上核对了 750,000 个矩阵条目和 3,727 个失配对。57 度只枚举标量不等式。排除 15 支、32 对的情形还需要第 4 节的结构证明。

Independent checks test 750,000 matrix entries and 3,727 failed pairs on 300 selected degree-seven systems. Scalar enumeration alone leaves the 15-branch, 32-pair candidate. The formal argument in Section 4 rules it out.

## 复现 · Reproduction

从解压后的 branchstability 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted branchstability directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Stability_ZH.pdf
typst compile en.typ Stability_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
