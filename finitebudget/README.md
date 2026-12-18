# 40　有限路径上任意条随机捷径的精确预算最优性

**Exact budget optimization for stochastic shortcuts on finite paths**

Zijia Zhang · Stochastic Shortcuts on a Path, XL · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/finitebudget/papers/FiniteBudget_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/finitebudget/papers/FiniteBudget_EN.pdf) · [Lean](FiniteBudgetMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/finitebudget/FiniteBudget_Lean4.zip) · [复算](checks/check.py)

对至少有 1000 个顶点的路径，允许任意可行条数的不同捷径。捷径必须连接非相邻顶点，开通后通行代价为一步。各边独立开通，概率之和 $s$ 不超过 1。

记 $A_n$ 为裸路径的平均步数除以 $n$，$M_n$ 为只增设一条常开合法捷径时该量的最小值。最优值恰为 $(1-s)A_n+sM_n$。任意布局超过此最小值的部分至少为两两开通概率乘积之和的 $1/75$。当 $s>0$ 时，取到最小值恰好要求全部预算集中在一条最优捷径上。1000 是充分界。

For every feasible positive number of distinct nonadjacent chords on a path of at least 1,000 vertices, the joint allocation and layout minimum is the linear interpolation between the bare path and the best one-chord path. A positive budget of at most one must be concentrated on one optimal chord. All traversals cost one hop.

**可复算实例 · Reproducible example**

以 0 为起点编号，1000 个顶点共有 498,501 条合法捷径。独立整数计算在 $(206,792)$ 与 $(207,793)$ 处得到相同的最小归一化距离 0.195675468。

The integer scan and breadth-first checks are supplementary computations. The general theorem is proved separately in Lean 4.19.0.

- `Grid40.point` proves a uniform bound for each activation state.
- `Grid40.place` embeds any desired legal chord without duplicates.
- `Grid40.finite_budget` gives the optimum, gap, attainment and equality criterion.
- `Grid40.unique_rate` proves uniqueness of the positive label when the pair sum vanishes.

## 复现 · Reproduction

从解压后的 finitebudget 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted finitebudget directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ FiniteBudget_ZH.pdf
typst compile en.typ FiniteBudget_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
