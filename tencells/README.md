# 67　57 度摩尔图十个独立类的商矩阵分类

**Quotients of degree-57 Moore graphs with ten independent cells**

Zijia Zhang · Stochastic Shortcuts on a Path, LXVII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/tencells/papers/Quotient_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/tencells/papers/Quotient_EN.pdf) · [Lean](QuotientMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/tencells/Quotient_Lean4.zip) · [复算](checks/check.py)

假设 57 度直径二摩尔图存在，且其 3250 个顶点分成十个非空独立类，同类顶点在每一类中的邻点数相同。即使不要求各类等大，也只有三种大小分布。指定各类间的邻点数后，在重排类标号的意义下，只有四种商矩阵通过必要条件。

Suppose a degree-57 Moore graph of diameter two admits an equitable partition into ten nonempty independent cells. Without assuming equal sizes, three size profiles remain. Up to relabeling, four quotients pass the arithmetic tests.

| 类大小与个数 · Cell sizes and counts | 商矩阵数 · Quotients |
| --- | --- |
| $10\times325$ | 1 |
| $6\times375 + 4\times250$ | 2 |
| $8\times399 + 57 + 1$ | 1 |

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 秩一等式与大小上界 · Rank-one identities and size bound | `Cells.kernel_minors`, `Cells.size_bound` |
| 两类之间的整数约束 · Integer pair restrictions | `Cells.pair_test`, `Cells.odd_entry`, `Cells.pair_filter` |
| 最大类与三种大小分布 · Largest cell and size profiles | `Cells.maximal`, `Cells.profiles` |

Lean 从图和划分的假设证明三种大小分布。正文进一步给出四种商矩阵的符号分类。独立程序枚举出 40 组总人数正确且两两相容的带符号类大小，只有四组通过行和与游走等式检验。尚未由这些商矩阵构造出相应的图。

Lean verifies the three size profiles from the graph and partition hypotheses. The manuscript derives the four quotients by assigning signs. An independent enumeration finds 40 signed lists with integral pair entries and the correct total size. Four survive row sums and the walk identity. Quotient feasibility does not establish graph existence.

## 复现 · Reproduction

从解压后的 tencells 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted tencells directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Quotient_ZH.pdf
typst compile en.typ Quotient_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
