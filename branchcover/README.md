# 52　摩尔图分支置换的局部检验与逆构造

**Local tests and reconstruction for Moore graph permutations**

Zijia Zhang · Stochastic Shortcuts on a Path, LII · 18 December 2026

[中文 PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchcover/papers/Cover_ZH.pdf) · [English PDF](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/branchcover/papers/Cover_EN.pdf) · [Lean](CoverMain.lean) · [核验记录](build-log.txt) · [完整证明包](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/refs/heads/main/branchcover/Cover_Lean4.zip) · [复算](checks/check.py)

给定可逆的分支匹配置换，构造一张 $k$ 正则、共有 $k^2+1$ 个顶点的候选图。每个无序分支对只取一个方向，将所有一步或两步路线按出发标号和到达标号计数。任意去掉一行和一列后，其余每项都恰为一，当且仅当所得图是直径二摩尔图。

For each unordered branch pair, count direct and two-step routes between leaf labels in one orientation. The candidate is a diameter-two Moore graph exactly when every entry left after omitting an arbitrary row and column in each table is one. The proof reconstructs the missing entries from the row and column sums.

| 结论 · Result | Lean 4.19.0 |
| --- | --- |
| 构图与覆盖 · Construction and coverage | `Chart.degree`, `Chart.order`, `Chart.moore_iff` |
| 行列和与子表 · Margins and subtable | `Chart.margin`, `Chart.test_iff`, `Chart.minor_iff` |
| 单向检验 · One orientation per pair | `Chart.oriented_iff` |
| 57 度特化 · Degree 57 | `Chart.degree57` |

对 57 度候选图，共检查 $1{,}596 \times 55^2 = 4{,}827{,}900$ 项等式。判据本身没有给出通过检验的 57 度置换族。独立复算穷举了度数 2、3、4 的有标号置换族，另检查了霍夫曼–辛格尔顿图的 50 个根及固定根下的 315 次匹配扰动。

For degree 57 the test has 4,827,900 entry equalities. It does not settle whether a passing family exists. Independent checks exhausted the labeled arrays for degrees 2, 3 and 4, then tested all 50 roots of the Hoffman–Singleton graph and 315 one-matching perturbations at one root.

## 复现 · Reproduction

从解压后的 branchcover 目录执行下列命令。请安装 elan、Git 和 Python 3.10 或更新版本。首次构建需要联网获取 Mathlib 缓存。使用空构建目录可以从源文件重新核验全部模块。复用同一目录可在中断后继续。

Run in the extracted branchcover directory with elan, Git and Python 3.10 or newer. Lean 4.19.0 and Mathlib v4.19.0 are pinned. Use an empty proof directory for a clean check. Lower the job count if memory is limited.

~~~sh
sha256sum -c SHA256SUMS
python3 -B checks/check.py
lake exe cache get
lake env python3 verify.py --jobs 4 --build-dir .proof
~~~

另附 Typst 源文件。PDF 可在页面顶部单独下载。Rebuild the PDFs using Typst 0.15.2 with Libertinus Serif, Liberation Sans, DejaVu Sans Mono and Noto Serif/Sans CJK SC.

~~~sh
cd papers
typst compile zh.typ Cover_ZH.pdf
typst compile en.typ Cover_EN.pdf
~~~

Zijia Zhang 发起并指导研究。ChatGPT 协助推导、计算、形式化与双语写作。工作稿未经同行评审，不主张优先权。

Zijia Zhang initiated and directed the project. ChatGPT assisted with derivations, calculations, formalization and bilingual drafting. This working manuscript has not been peer reviewed and makes no priority claim.
