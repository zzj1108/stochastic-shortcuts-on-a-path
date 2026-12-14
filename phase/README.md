# 路径图上三条随机捷径的最优布局相变与回归现象

**Phase transitions and re-entry of optimal layouts for three stochastic shortcuts on a path**  
Zijia Zhang · Paper IV · 14 December 2026 · Working manuscript / 研究工作稿

[中文论文](papers/Reentry_ZH.pdf) · [English manuscript](papers/Reentry_EN.pdf) · [Lean](PhaseMain.lean) · [Build log](build-log.txt) · [Checks](checks/) · [GitHub archive](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/main/phase/Reentry_Lean4.zip)

## 主要结果

在无向路径上预设三条不同的非路径边，允许共享端点。每条捷径以相同概率 $p$ 独立开通，所有边均长 1。最小化无序点对的期望总距离。布局在开通前固定。若它在两个概率下达到全局最优，却在中间某个概率下严格失去最优性，就发生了回归。三个概率均严格位于 $(0,1)$ 内。

**最小规模是 18 个顶点。** 顶点从 0 开始编号。布局 A 为 $(2,10),(2,15),(6,15)$，布局 B 将最后一条边换成 $(7,15)$。

![Layouts A and B](papers/layouts.svg)

下图是 18 点路径的全局相图。A 在 $p=3/5$ 最优，在 $p=3/4$ 被 B 超过，在 $p=7/8$ 再次最优。每个色块表示一个最优收益组合，左右相邻的组合在分界点并列。前五个分界标签为近似值。论文第 3 页给出精确根式的定义。

![Seven profiles in eight phases](papers/phases.svg)

## What the proofs establish

For a layout let $S,T,U$ be the sums of the savings in total distance over states with exactly one, two and three usable shortcuts, respectively. The expected saving is

$$G(p)=p(1-p)^2 S+p^2(1-p)T+p^3 U.$$

With $x=p/(1-p)$, maximizing the gain amounts to maximizing $S+Tx+Ux^2$. A and B have profiles $(896,1287,505)$ and $(872,1303,503)$. Their gain difference is $2p(3p-2)(7p-6)$. This pairwise identity and the global coverage argument together give the last two switches. A wins from $p=(\sqrt{721}-7)/(\sqrt{721}+7)$ through $2/3$, then from $6/7$ to 1, including both ties. B wins on $[2/3,6/7]$. At $p=0$ every layout ties. At $p=1$ every feasible profile with $U=505$ wins. Optimality concerns profiles and does not imply a unique layout.

The no-return proof includes ties at the outer probabilities. A quadratic which is nonnegative at two positive points and strictly negative in between must have positive constant and quadratic coefficients. For each order below 18 the retained profiles exclude such a pair. Orders below 4 admit no legal layout. For orders above 18 we make no classification claim. The distance packing in this project is specialized to at most 18 vertices.

## Proof map / 证明索引

| Claim / 内容 | Lean source | Main declarations in namespace `Packed` |
| --- | --- | --- |
| Graph distances / 图距离 | [Shortcuts](Shortcuts.lean), [GraphModel](GraphModel.lean) | `graph_exact`, `cost_on_path` |
| Exact integer evaluation / 整数批量计算 | [Packed](Packed.lean), [Digits](Digits.lean), [Grid](Grid.lean), [Distance](Distance.lean), [GraphModel](GraphModel.lean) | `exactUpdate`, `rem_exact`, `packed_score` |
| Every legal triple / 所有合法三元组 | [Coverage](Coverage.lean), [Join18](Join18.lean) | `cover`, `census18` |
| Reduction for every positive odds value / 全区间排除 | [Envelope](Envelope.lean), [Reduction](Reduction.lean), [Hull18](Hull18.lean) | `exclude`, `of_data`, `Hull.iff_top`, `hull18` |
| Obstruction / 回归的必要条件 | [Obstruction](Obstruction.lean), [Reduction](Reduction.lean) | `affine_interval`, `return_test`, `no_return` |
| Exact diagram / 精确相图 | [Roots](Roots.lean), [Diagram](Diagram.lean) | `thresholds`, `phase_diagram` |
| Main results / 主结论 | [PhaseMain](PhaseMain.lean) | `by_states`, `witnessA`, `witnessB`, `reentry_window`, `endpoints`, `first_return` |

The probabilistic model is given by the seven nonzero state weights under independent equal availability. The empty state saves zero. Lean proves the expansion for the state weights, with no separate probability-space construction. For each order, `SetN.lean` specifies the covering list L and the retained list H. The 106 `CaseN_*.lean` files use kernel reduction to check slices. `JoinN.lean` assembles coverage. `HullN.lean` checks the feasible witnesses, strict exclusions and, through order 17, the order condition. No minimality of the reduced lists is required.

## Rebuild / 复现

Run inside this directory or the extracted project with Elan, Git and Python 3 installed. The toolchain is Lean 4.19.0. Mathlib is pinned by the manifest. A new build directory requests a clean verification.

```sh
lake exe cache get
lake env python3 verify.py --jobs 3 --build-dir .proof-build
```

Use `--jobs 1` for lower memory use. Reusing a build directory resumes by source and dependency digests. The [recorded run](build-log.txt) used Linux, a local Mathlib cache and a fresh directory, first checking the enumeration and then its dependent proofs. All 164 project modules passed. The 18 axiom reports contain only `propext`, `Classical.choice` and `Quot.sound`. The verifier rejects warnings, proof placeholders and native decision procedures. Standard Mathlib dependencies are supplied by the cache.

从本目录按上述命令复现。验证脚本会检查 Lean 版本、证明占位符、编译警告和公理依赖。构建目录可断点续用。随附结果共 164 个本地模块、18 项公理依赖报告。有限检查在 Lean 内核中完成，以下 C++ 和 Python 程序仅供交叉核对。

## Independent audit / 独立复算

```sh
g++ -O3 -std=c++17 checks/enumerate.cpp -o enumerate
./enumerate 4 18 > regenerated.txt
diff checks/frontiers.txt regenerated.txt
g++ -O3 -std=c++17 checks/bfs.cpp -o bfs
./bfs regenerated.txt
python3 checks/certificates.py > regenerated.tsv
diff checks/cuts.tsv regenerated.tsv
```

The [frontiers](checks/frontiers.txt) use headers `N order layout_count frontier_size`. Each data row gives S, T, U and three edges as six endpoints. The [BFS audit](checks/bfs.log) checks coverage, pairwise nondominance and the first witness in lexicographic order across 1,174,428 layouts. The [145 cut certificates](checks/cuts.tsv) give the discarded row, two rivals, the rational split and the integer tests of §4. Run Python with assertions enabled.

Use [zh.typ](papers/zh.typ) and [en.typ](papers/en.typ) with Typst and the Libertinus Serif, Noto CJK and DejaVu Sans fonts. Regenerate the two SVG figures with `python3 checks/figures.py`. The displayed decimals are for orientation.

This continues [Paper III, §12](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/4e316e46a1da36ee3f3e522c3de28e3c4ee269c7/endpoint). The author selected the research direction. ChatGPT assisted with derivation, computation, formalization, figures and drafting. The manuscript has not been peer reviewed and makes no priority claim.  
本工作承接第三篇第 12 节。作者确定研究方向，ChatGPT 协助推导、计算、形式化证明、制图及双语写作。工作稿尚未经同行评审，不主张文献优先权。
