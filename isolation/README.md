# Paper XX · When can an optimal three-shortcut layout return?

**三条随机捷径的最优布局何时无法回归？**  
Zijia Zhang · 17 December 2026 · Working manuscript / 研究工作稿

[中文论文](papers/Isolation_ZH.pdf) · [English manuscript](papers/Isolation_EN.pdf) · [Lean and sources ZIP](Isolation_Lean4.zip) · [Lean entry point](IsolationMain.lean) · [Build log](build-log.txt) · [Rational checks](checks/audit20.txt)

## 主要结果

在路径上预设三条双向捷径，每条以相同概率独立开通。目标是最小化两点间的期望最短距离。回归要求同一个布局先全局最优，在某个中间概率严格落败，随后重新全局最优。两次最优都允许并列。

- 连续单位区间上，捷径开通后免费。若某个布局在 $p\\in[0.24,0.26]$ 全局最优，则在其他任何正概率 $r$ 下都严格落败。损失至少为 $r(r-p)^2/400$。若 $r$ 也在该区间内，损失至多为 $7r(r-p)^2$。零概率时所有布局并列。
- 有限模型使用三条不同的单位长非路径边。若两次最优至少一次在上述区间内，则回归宽度为 $O(n^{-1/2})$，归一化的中间损失为 $O(n^{-3/2})$。若确有严格落败，宽度还有 $\\Omega(n^{-5/2})$ 下界。这里用有序点对的期望距离总和除以 $n^3$。
- 若路径规模趋于无穷且其中一次最优的概率趋于区间内任意一点，则另一次最优的正概率也必趋于同一点。两次均须是正概率，但可以从区间外逼近。

只在中间落败时进入该区间，不能直接应用宽度定理。界中的常数很大，适合研究渐近尺度。18、26、40 点的已知回归均在较高概率处。是否有无穷多个规模发生精确全局回归仍然未知。

## Results and scope

Three labelled bidirectional shortcuts open independently with a common probability. A return means two global wins of one layout, possibly tied, separated by a strict loss.

Let $I=[0.24,0.26]$. On the continuum interval, an optimizer at $p\\in I$ has excess cost at least $r(r-p)^2/400$ at **every** $0<r\\le 1$. For $r\\in I$ it is also bounded above by $7r(r-p)^2$. The exponent is sharp. The constants need not be sharp.

For an $n$-vertex path with three distinct unit non-path edges, divide the expected ordered distance sum by $n^3$ to get $V$. Let $v$ win at $0<\\alpha<\\gamma\\le 1$ with at least one win in $I$, and set $h=\\gamma-\\alpha$. For $n\\ge 5$ we prove $nh^2\\le 35000000$, improving to $1942800$ for $n\\ge 60000000$. If $D=V_\\beta(v)-V_\\beta(w)>0$ for any legal competitor at $\\alpha<\\beta<\\gamma$, put $K=1.8\\times 10^9$. Then

$$
1\\le K n^{5/2}h,\\qquad D\\sqrt n\\le K\\beta(\\beta-\\alpha)(\\gamma-\\beta),\\qquad D n^{3/2}\\le 1.575\\times 10^{16}.
$$

As $n$ grows, if one positive winning probability tends to a point of $I$, the other must approach the same point, even if both remain outside. A layout can vary with the path size. The existence of exact global returns for infinitely many path sizes is open.

## Proof guide / 证明索引

| Step | Declarations | Source |
| --- | --- | --- |
| Localization with error / 近似最优解的定位 | `sublevel20`, `force20` | [Orient20](Orient20.lean), [Merge20](Merge20.lean) |
| Opposed trials / 反向位移 | `Shift20.opposed`, `project20`, `robust20` | [Shift20](Shift20.lean), [Project20](Project20.lean) |
| Continuum loss / 连续模型损失 | `anchor_loss20`, `isolated20`, `sharp_order20` | [Project20](Project20.lean), [IsolationMain](IsolationMain.lean) |
| Curvature / 曲率 | `arch_cost20`, `curvature20` | [Bridge20](Bridge20.lean), [Rigidity20](Rigidity20.lean) |
| Discriminant / 判别式 | `disc20`, `width_floor20` | [Lattice20](Lattice20.lean) |
| Width and depth / 宽度与损失 | `finite_loss20`, `width20`, `window20` | [Finite20](Finite20.lean) |
| Endpoint limits / 端点极限 | `off_band20`, `endpoint_limit20` | [IsolationMain](IsolationMain.lean) |

## Reproduction / 复现

Use the repository root or the extracted `PaperXX/` directory. Keep `stability/` and `isolation/` side by side. The ZIP contains all 311 project modules, the proof driver, the pinned dependency manifest, manuscript sources and the rational checks. The two PDFs are linked separately above. Install Lean via elan and Python 3.10 or newer. Initial setup needs network access for the Lean toolchain and Mathlib.

在仓库根目录或解压后的 `PaperXX/` 运行以下命令。首次构建需要下载依赖。若内存不足，可以将并发数改成 1。两个 PDF 可由页首链接单独下载。

```sh
cd stability
lake exe cache get
lake env python3 ../isolation/verify.py --jobs 4 --build-dir ../check
python3 -B ../isolation/checks/audit20.py
```

For a fresh check choose an empty build directory. The driver stages Paper XIX and XX sources together and checks the import closure of `IsolationMain`. The recorded Lean 4.19.0 run covered 280 previous and 31 new modules, with 443 axiom reports for 403 distinct declarations. Only `propext`, `Classical.choice` and `Quot.sound` are allowed. The driver rejects placeholders, new axioms, unsafe declarations and `native_decide` in project sources.

The [independent Python check](checks/audit20.py) uses rational arithmetic to verify the shift identity with 136 nonzero monomials, test 54 cases by direct integration and recompute the pairwise profiles at orders 18, 26 and 40. The earlier exhaustive global checks for these paths belong to Papers IV, VI and VII. These checks are separate from Lean.

从空构建目录开始可完全重验。若目录已存在，脚本会按输入摘要复用未改变的模块。Python 的三个有限例子仅核对两布局之间的差，完整全局性证明见第四、六、七篇。

The bilingual [Typst source](papers/main.typ) shares two vector diagrams. To rebuild with Typst, Noto CJK, Libertinus Serif and DejaVu Sans installed, run from `isolation/`.

```sh
python3 -B checks/figures.py
typst compile papers/en.typ papers/Isolation_EN.pdf
typst compile papers/zh.typ papers/Isolation_ZH.pdf
```

Zijia Zhang initiated and directed the project. ChatGPT contributed to formulation, derivations, proofs, formalization, computational checks, diagrams and bilingual writing. The manuscript is unreviewed and makes no priority claim.

Zijia Zhang 发起并指导项目。ChatGPT 参与问题提出、推导、证明、形式化、计算复核、制图和双语写作。本稿未经同行评审，不主张优先权。
