# 50　摩尔图的距离增量极值与双边故障重构

**Distance sums and reconstruction from edge failures in Moore graphs**

Zijia Zhang · Stochastic Shortcuts on a Path, L · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/shock/papers/Shock_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/shock/papers/Shock_EN.pdf) · [Lean](ShockMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/shock/Shock_Lean4.zip) · [复算](checks/check.py)

设直径二摩尔图的度数为 $k\ge 2$，删去 $m<k$ 条不同的边。令 $Q$ 为其中互不共端点的无序边对数。全图有序异点对的距离总和增加了

$$
\Delta=m(4k+3-m)+2Q.
$$

星形故障达到最小值，匹配故障达到最大值，两者分别给出全部取等情况。当 $3\le m<k$ 时，第二小值比最小值大 $2(m-2)$。当 $k\ge 3$ 时，用边的编号和全部双边故障增量表可以恢复原图，顶点命名除外。57 度的结论以图的存在为前提。

In a diameter-two Moore graph, the increase in the ordered distance sum depends only on the degree, the failure count and the number of disjoint pairs of failed edges. We prove the exact extrema, their equality cases, the sharp gap to the second minimum, and a reconstruction algorithm using only labeled two-edge responses. The degree-57 statement is conditional.

| 证明内容 · Result | Lean 4.19.0 |
| --- | --- |
| 最短距离与总和 · Shortest distances | `Moore.metric_after`, `Moore.increase_sum` |
| 精确公式与极值 · Identity and extrema | `Clean.pair_formula`, `Clean.extrema`, `Moore.attainment` |
| 第二小值 · Second minimum | `Clean.next_bound`, `Moore.next_attainment` |
| 双边故障重构 · Reconstruction | `Clean.probe`, `Clean.row_algorithm`, `Clean.reconstruct` |
| 57 度条件推论 · Conditional specialization | `Moore.example57` |

核验包括 16 个本地模块和 62 项公理检查。广度优先搜索另行复算 16,919 组。对五边形和彼得森图穷举了全部允许的故障集，对霍夫曼–辛格尔顿图穷举至两条故障边，并检查了 1,391 组更大的故障集。

The Lean build covers 16 local modules and 62 axiom reports. Independent breadth-first searches checked 16,919 cases. All allowed failure sets were tested on the pentagon and the Petersen graph. On the Hoffman–Singleton graph the check was exhaustive up to two failures and tested 1,391 larger sets.


## 复现 · Reproduction

从解压后的 shock 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted shock directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Shock_ZH.pdf
typst compile en.typ Shock_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
