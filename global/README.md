# Optimal re-entry on the 26-vertex path and an exact sampling test for three stochastic shortcuts

**26 点路径上的最优布局回归与精确采样判据**  
Zijia Zhang · Paper VI · 14 December 2026 · Working manuscript / 研究工作稿

[中文论文](papers/Global_ZH.pdf) · [English manuscript](papers/Global_EN.pdf) · [Lean entry point](GlobalMain.lean) · [Verification log](build-log.txt) · [Complete ZIP](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/raw/main/global/Global_Lean4.zip)

## The 26-vertex result · 26 点的全局结论

On a path with vertices 0 through 25, choose three distinct unit shortcuts in advance. Each shortcut is independently available with probability $0<p<1$. Path edges are always present. The objective is the expected sum of shortest-path distances over unordered pairs.

两种布局都选 $(3,15)$ 和 $(3,22)$。A 的第三条边为 $(9,22)$，B 的第三条边为 $(10,22)$。目标是使所有无序点对的最短距离之和的期望最小。下面的色块显示所有 4,455,100 种合法布局之间的全局比较，横轴仅截取概率区间 $[0.55,0.96]$。

![Winning profiles 7, A, B, A, 10 over the displayed probability range](papers/intervals.svg)

| Availability | Globally winning profile | Outcome for A |
| --- | --- | --- |
| $3/5$ | A | Wins · 最优 |
| $3/4$ | B | Loses · 落败 |
| $12/13$ | A | Returns · 回归 |
| $19/20$ | 10 | Loses permanently · 再次落败，此后不再最优 |

There are 14 open phases and 13 distinct winning profiles. Only A's profile re-enters and no profile returns twice. A profile records the sums of savings over the states of sizes one, two and three. Distinct edge sets may give the same profile. A return allows ties at the two winning observations and requires a strict loss in between.

完整相图的编号顺序为 **0 → 1 → 2 → 3 → 4 → 5 → 6 → 7 → A → B → A → 10 → 11 → 12**。A、B 是 8、9 号。每个编号代表一个收益组合。共享同一组合的不同布局始终并列。

Write $P(x)=x/(1+x)$. The four boundaries in the figure are

$$
\alpha=P\left(\frac{\sqrt{2568}-18}{22}\right),\quad
\beta=P\left(\frac{17-\sqrt{136}}{3}\right),\quad
\gamma=P\left(\frac{17+\sqrt{136}}{3}\right),\quad
\delta=P\left(\frac{33+\sqrt{1617}}{4}\right).
$$

A wins exactly on $[\alpha,\beta]\cup[\gamma,\delta]$. B wins exactly on $[\beta,\gamma]$. Thresholds include ties. For the remaining crossings see Section 2 of either manuscript.

## Sampling theorem · 等距采样判据

Suppose a fixed layout wins at both endpoints of a probability interval contained in $(0,1)$. For $H=\binom n3$, every integer denominator $D\ge 3H-2$ suffices to detect whether a strict loss occurs inside. Check the grid points $i/D$ strictly between the given endpoints. The criterion presupposes the two endpoint wins.

对任意路径规模，只要同一布局在给定的两个概率点都最优，就能用上述有限网格判定中间是否曾严格落败。这个结论不能直接用来搜索尚未知晓的两个最优点。

![For an abstract example with payoff cap 5, the grid of denominator 12 misses the loss and 13 detects it](papers/mesh.svg)

For arbitrarily large payoff caps $H$, denominator $3H-3$ can miss the entire loss interval in the broader model of monotone integer payoffs. Sharpness for actual paths remains open.  
抽象反例没有证明真实路径的网格界也同样紧。上图只展示抽象反例。

## Proof map · 形式化证明索引

| Claim | Lean files and key declarations |
| --- | --- |
| Graph distance and state expansion | [Shortcuts](Shortcuts.lean), [GraphModel](GraphModel.lean), [Global26](Global26.lean) · `graph_exact`, `packed_score`, `by_states` |
| Grouped upper bounds | [Boxes](Boxes.lean), [BoxProof](BoxProof.lean), [Coverage](Coverage.lean) · `Fast.encloses`, `Fast.cover` |
| Kernel checks for all triples | [AllTests](AllTests.lean), [Join26](Join26.lean) · 1,252 slice checks in 105 files, assembled by `census26` |
| 58 covering rows, 45 eliminations, 13 retained | [Set26](Set26.lean), [Envelope](Envelope.lean), [Hull26](Hull26.lean) · `exclude`, `hull26` |
| Exact boundaries and re-entry | [Roots](Roots.lean), [Diagram](Diagram.lean), [Global26](Global26.lean) · `phase_diagram`, `windows`, `global_return`, `unique_return`, `no_second_return` |
| Arbitrary order and abstract sharpness | [Path](Path.lean), [Sampling](Sampling.lean), [Mesh](Mesh.lean), [Sharp](Sharp.lean) · `strict_width`, `path_mesh`, `sharp` |
| Order 40, pairwise only | [Order40](Order40.lean) · `Pair40.difference`, `Pair40.pair` |
| Combined statements | [GlobalMain](GlobalMain.lean) · `Packed.bounded_return`, `Reentry.uniform_and_sharp` |

The finite computation uses the `Packed` namespace, with sorted triples and 26-column distance tables. The general theorem uses `Reentry` and arbitrary path length with ordered, distinct edges. Both formalizations verify the distance calculation against walks and use the explicit weights for independent state availability. They do not construct an independent probability space. This project includes and adapts modules from [Paper IV](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/d45a9ff39c50a06d62e44919c86780c0141d0d7d/phase) and [Paper V](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/tree/5ceb2d9c87c9c0b084f581a59abdc7dd9447ddde/returns).

有限计算和一般定理分别使用适合各自的距离表示。二者都以图上行走定义核验最短距离，独立开通的各状态权重直接写入定义。40 点仅证明指定两种布局的反超，尚未完成全局最优性的形式化验证。是否有无穷多个出现全局回归的路径规模仍待研究。

## Reproduce · 复现

Install elan, Git and Python 3.10+. Run from this directory in the repository or the extracted ZIP. Lake uses Lean 4.19.0 and the pinned Mathlib manifest. Fetching the dependencies and cache requires network access. Start with an empty build directory for a fresh verification.

```sh
lake exe cache get
lake env python3 verify.py --jobs 3 --build-dir .proof-build
```

The verifier checks local source and dependency digests for resumable builds. It rejects warnings, proof placeholders and native decision procedures. The [recorded build](build-log.txt) checked 131 local modules and 45 axiom reports. The reported dependencies are limited to `propext`, `Classical.choice` and `Quot.sound`. The proof uses `decide +kernel` for finite checks. Reduce parallelism to `--jobs 1` if memory is limited.

以上命令会核验 131 个本地模块与 45 项公理依赖报告。指定空目录可重新核验，复用目录可断点续跑。C++ 和 Python 仅作独立交叉检查，Lean 证明不依赖其运行结果。

### Independent audit · 独立复算

```sh
g++ -O3 -std=c++17 checks/enumerate.cpp -o enumerate
./enumerate 26 26 > regenerated.txt
diff checks/frontier.txt regenerated.txt
g++ -O3 -std=c++17 checks/bfs.cpp -o bfs
./bfs regenerated.txt
python3 checks/certify.py > regenerated-cuts.txt
diff checks/certificates.txt regenerated-cuts.txt
```

Run Python with assertions enabled. The [BFS audit](checks/bfs.log) checks coverage, nondominance and the lexicographically first witness for each frontier row. The [integer certificate audit](checks/certificates.txt) includes four sample winners, all 45 cuts, crossing brackets and 31 instances of the abstract construction.

### Typesetting · 双语稿

With Typst, Libertinus Serif, Noto Serif CJK SC, Noto Sans CJK SC and DejaVu Sans installed, run

```sh
python3 checks/figures.py
typst compile papers/zh.typ papers/Global_ZH.pdf
typst compile papers/en.typ papers/Global_EN.pdf
```

The author selected the research direction. ChatGPT assisted with mathematical derivation, proofs, computation, figures and bilingual drafting. This manuscript has not been peer reviewed and makes no priority claim.  
作者选定研究方向。ChatGPT 协助推导、证明、计算、制图与双语写作。本文未经同行评审，不主张优先权。
