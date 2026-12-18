# 60　57 度摩尔图分支分块的局部失配下界

**Local bounds on incompatible branch partitions in degree-57 Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, LX · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchobstruction/papers/Obstruction_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchobstruction/papers/Obstruction_EN.pdf) · [Lean](ObstructionMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/branchobstruction/Obstruction_Lean4.zip) · [复算](checks/check.py)

假设存在 57 度直径二摩尔图。取任意根，把第二层的 57 个分支各自等分为 $b$ 块，每块 $d=56/b$ 个点。若某对分支之间的完美匹配不能把整块映到整块，就称这对分支失配。记至少参与一次失配的分支数为 $s$。若其中一支与 $g$ 支失配，则

$$s \geq \max(9,b+2),\qquad 57-s \leq (g-1)(d-1).$$

In a hypothetical degree-57 Moore graph, partition every second-layer branch into the same number of equal blocks. Count each unordered pair of branches once if its matching fails to carry whole blocks to whole blocks. The bounds apply to all roots. The last column assumes one branch has no failures, as happens if its partition is transported to every other branch by direct matching.

| 每支块数 · Blocks | 每块点数 · Size | 涉及分支数下界 · Affected | 失配对下界 · Pairs | 有相容基准支 · With a compatible base |
| ---: | ---: | ---: | ---: | ---: |
| 2 | 28 | 9 | 14 | 14 |
| 4 | 14 | 9 | 23 | 23 |
| 7 | 8 | 9 | 29 | 36 |
| 8 | 7 | 10 | 29 | 45 |
| 14 | 4 | 16 | 29 | 54 |
| 28 | 2 | 30 | 29 | 56 |

| 证明内容 · Result | Lean 4.19.0 |
| --- | --- |
| 失配判据与符号 · Matching criterion | `Split.pair_criterion`, `Split.sign_bound` |
| 特征向量与支数 · Support | `Split.witness_vector`, `Split.nine` |
| 逐支约束 · Local bound | `Moore.propagation`, `Split.degree_rule` |
| 无序对数与下界 · Pair counts | `Split.double_count`, `Split.rooted_bound`, `Split.anchored_bound` |

第 59 篇的迹矛盾保证至少一次失配。这里用交换子和公共邻点唯一性限制失配的分布。独立程序核对了 57 度的整数约束，并在 7 度霍夫曼–辛格尔顿图上检验 8,750 种基准分支生成的分块。尚未证明这些下界能取到，也未解决 57 度摩尔图是否存在的问题。

Paper 59 supplies the noncommutation result. A commutator and uniqueness of common neighbors constrain the distribution of failures. Independent checks cover the degree-57 arithmetic and 8,750 transported partitions on the degree-seven Hoffman–Singleton graph. Neither attainment nor existence is asserted.

## 复现 · Reproduction

从解压后的 branchobstruction 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted branchobstruction directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Obstruction_ZH.pdf
typst compile en.typ Obstruction_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
