# Paper XXII · Exchange bounds and endpoint separation for stochastic shortcuts on a path

**路径上随机捷径的替换判据与最优端点分离界**

Zijia Zhang · 17 December 2026 · 研究工作稿 / Working manuscript

[中文 PDF](papers/Exchange_ZH.pdf) · [English PDF](papers/Exchange_EN.pdf) · [Lean 4](ExchangeMain.lean) · [构建日志 / Build log](build-log.txt) · [独立复算 / BFS](checks/audit.txt) · [系列目录 / Index](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/main/README.md)

## 能排除哪些布局？

路径的顶点编号从 0 到 $n-1$。三条不同的无向单位捷径独立地以同一概率 $0<p\le1$ 开通。目标是最小化所有无序点对的期望距离之和。

- 若 $n\ge7$，全局最优布局中每条捷径的跨度 $h$ 都满足 $98h>n+89$。跨度指两端点在原路径上的距离。
- 若 $n\ge106$，跨度为 2 的边在任何最优三捷径布局中都不可能出现。固定另外两条边后，存在同一条替代边，在被替换的位置开通时严格改善全部四种背景状态。106 是充分门槛，未证明最小。
- 对任意非负整数 $w$，若 $(98p-97)n\ge294w+107$，则能从六个端点中选出四个，按原路径位置排列后相邻间距都大于 $w$。这给出集中布局重新胜出的概率上界。
- 两两反超仍不能保证全局回归。无穷多个规模的精确全局回归问题在本稿中仍未解决。

![Isometric block and internal substitute](papers/block.svg)

## What the exchange test does

With fewer than $k$ background edges, one of $k$ prescribed consecutive equal blocks of length $s$ stays isometric in every background state, provided $s\ge2$ and $ks<n$. Every internal nonedge of this block can be inserted without duplicating a background edge. Its marginal saving dominates the corresponding saving on the isolated block. These statements give a necessary test for optimality under one-edge replacements, valid even for correlated availability if the joint law of slots is fixed and the tested slot has positive opening probability.

In the independent common-probability three-edge model, the finite bounds above exclude bounded spans at large orders and force four separated endpoints for high availability. The last-win test in §7 uses only optimality at the last observation. No sharpness of the constants 98, 106 or 294 is claimed.

## 运行一个替换例子 · Try a replacement

Run from this directory with Python 3.9 or newer. Supply the order, the endpoints of the tested edge and the two remaining pairs. Use zero-based coordinates. The script prints the four differences in the sum of distances and checks whether the same substitute improves every active state. Failure of a particular substitution is inconclusive.

```sh
python3 checks/replace.py 106 18 20 18 24 19 23
python3 checks/replace.py 106 18 20 18 24 20 23
python3 checks/audit.py
```

两例都是第 21 篇七点核心在 $L=18$ 时的布局。将 $(18,20)$ 换为 $(41,63)$ 后，只要该位置开通，距离总和至少减少 45,077。复算程序采用独立的广度优先搜索，检查 7 至 10 点的背景集合与单边插入、30 个余数类的多项式系数、直至 100,000 点的取整不等式及正文例子。计算记录见 [audit.txt](checks/audit.txt)。

## Proof map · 定理与文件

| Text | Lean source | Declarations |
| --- | --- | --- |
| §1 · Simultaneous isometry | [Kernel22](Kernel22.lean), [Slopes22](Slopes22.lean), [Blocks22](Blocks22.lean), [Interior22](Interior22.lean) | `annihilate`, `protected_block`, `isometric`, `insert_block` |
| §2 · Marginal bounds | [Cuts22](Cuts22.lean), [Cone22](Cone22.lean), [Margin22](Margin22.lean), [Law22](Law22.lean) | `upper`, `parity`, `lower`, `sharp_lower`, `dominates`, `reply_floor`, `improve` |
| §§3–4 · Interior trial | [Trial22](Trial22.lean), [Rounds22](Rounds22.lean), [Bridge22](Bridge22.lean) | `trial_exact`, `trial_reply`, `check30`, `check_all`, `refined_floor` |
| §§4–5 · Three slots | [Triple22](Triple22.lean), [Cost22](Cost22.lean), [ExchangeMain](ExchangeMain.lean) | `exchange_id`, `high_cycle`, `all_lengths`, `replace_two`, `no_two` |
| §§5–7 · Endpoint packing | [Detour22](Detour22.lean), [Bands22](Bands22.lean), [Spread22](Spread22.lean), [ExchangeMain](ExchangeMain.lean) | `exclude_parallel`, `exclude_triangle`, `no_bands`, `greedy`, `four_sites`, `return_test` |

All new declarations are under `Reentry.Exchange`. Five local dependencies from [Paper V](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/releases/tag/paper-05-v1) are included. The 17 new modules use explicit finite sums for distance savings and conditional expectations. In the general model the conditional law is input data. In the independent three-edge model the expansion is linked to the original seven-state objective. Numerical audits, the interpretation of probabilities, references and asymptotic prose are separate from the kernel checks.

## 复现证明 · Rebuild

在解压得到的 exchange 目录中运行。需安装 elan 和 Python，首次下载所固定版本的工具链与 Mathlib 需要联网。使用新的构建目录可从头核验。

From the extracted `exchange` directory with elan and Python installed, run the following commands. Initial setup requires network access to fetch dependencies.

```sh
lake exe cache get
lake env python3 verify.py --jobs 2 --build-dir .check22
```

Lean 4.19.0 and Mathlib v4.19.0. A clean build compiled 22 local modules. The verifier rejects warnings and checks 52 axiom reports covering 51 distinct declarations. The dependency reports use only `propext`, `Classical.choice` and `Quot.sound`. No local proof uses `sorry`, `admit`, `native_decide` or an extra axiom. To compare the supplied file digests on Linux, use `sha256sum -c SHA256SUMS` before rebuilding the PDFs.

Rebuild the manuscripts with Typst 0.15.2, Noto Serif CJK SC, Noto Sans CJK SC and Liberation Sans.

```sh
typst compile papers/zh.typ papers/Exchange_ZH.pdf
typst compile papers/en.typ papers/Exchange_EN.pdf
```

研究工作稿，未经同行评审。Zijia Zhang 发起并指导研究，ChatGPT 参与问题设计、数学推导、形式化、计算、制图及双语写作。

Zijia Zhang initiated and directed this project. ChatGPT assisted in problem formulation, proofs, formalization, computation, illustration and bilingual writing. This working manuscript has not been peer reviewed. No priority claim is made.
