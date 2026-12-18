# 35　固定开通概率总和时三条随机捷径的最优距离极值

**Extremes of the optimal distance for three stochastic shortcuts with a fixed probability budget**

Zijia Zhang · Stochastic Shortcuts on a Path, XXXV · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/allocation/papers/Allocation_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/allocation/papers/Allocation_EN.pdf) · [Lean](AllocationMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/allocation/Allocation_Lean4.zip) · [复算](checks/check.py)

## 固定总和下的全局极值 · Global extrema at fixed total rate

在单位区间上布置三条独立开通的双向免费捷径。对每组概率 $p=(x,y,z)$，允许重新安排全部端点，用 $V(p)$ 表示两个独立均匀点之间能达到的最小平均距离。固定 $s=x+y+z\le 1$，各项非负。

- 若 $s>0$，最有利的分配恰为 $(s,0,0)$ 的三种排列。把概率集中到一条捷径，最优平均距离达到最小值。
- 最不利的分配只有 $(s/3,s/3,s/3)$，此时即使重新优化端点，平均距离仍然最大。
- 当 $s=0$ 时，只有一个可行分配，两个极值相等。

![Three minimizing vertices and a unique maximizing centroid for each positive fixed budget at most one](papers/budget.svg)

For each probability triple let $V$ be the expected distance **after** globally optimizing the layout. Set $c=(s,0,0)$, $b=(s/3,s/3,s/3)$, $E=xy+xz+yz$ and $P=s^2/3-E$. For every nonnegative allocation with $s\le 1$,

$$
V(c)=\frac{1-(\sqrt{2}-1)s}{3},\qquad
V(c)+\frac{E}{20}\le V(p)\le V(b)-\frac{P}{300}.
$$

The minimum is attained precisely at the vertices and the maximum precisely at the centroid. The range is at least $s^2/60$. For example, with $s=3/4$, the optimized distance for three rates of one quarter exceeds the optimum for $(3/4,0,0)$ by at least $3/320$. The argument does not assume a particular geometry at the balanced point.

这里的极值比较针对概率分配。该定理未给出 $s>1$ 时的分类，也未证明任意两次中间分配之间的单调性。

## 证明与核验 · Verification

| Source | Key results |
| --- | --- |
| [Budget35](Budget35.lean) | Pair mass, sum of squares, cubic deficit and Schur's inequality |
| [Lower35](Lower35.lean) | A separate lower bound for each open state, equality at concentration |
| [Upper35](Upper35.lean) | Average over six permutations and positive coefficient bounds |
| [AllocationMain](AllocationMain.lean) | The two extrema, both equality cases, the radical formula and a range bound |

主定理为 LimitPath.Budget35.fixed_budget，精确最小值与极差下界分别见 exact_minimum 和 range_gap。核验记录覆盖 229 个模块，包括 4 个新增模块和 225 个与第 33 篇相同的已核验依赖。425 条公理报告覆盖 388 个不同声明。

The Lean log lists only propext, Classical.choice and Quot.sound. A separate exact test checks 1365 permutation identities across three fixed layouts and 455 triples. No sample is used in the universal proof. The archive includes the local Lean sources and pinned Mathlib manifest.

## 复现 · Reproduction

从解压后的 allocation 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted allocation directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件、矢量图和绘图脚本。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC. The SVG is included. Its optional generator uses ReportLab.

~~~sh
cd papers
typst compile zh.typ Allocation_ZH.pdf
typst compile en.typ Allocation_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
