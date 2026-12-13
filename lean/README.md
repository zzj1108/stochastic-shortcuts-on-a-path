# 路径图上两条随机捷径的首个布局转变

给一条路径预设两条不同的单位捷径，每条独立地以概率 `p` 开通。对所有无序点对计算最短距离总和。这个项目证明了低概率最优布局第一次被追平并超越的概率，并给出了论文两项渐近定理及附表的机器证明。

## 复现

在系统上安装 **Lean 4.19.0** 和 **Python 3.9 或更高版本**。解压整个文件后，在解压目录中执行以下命令。只需要 Lean 随附的标准库和 Python 标准库。

```sh
python verify.py
```

脚本从新的临时目录开始调用 Lean。每个源文件通过后才检查依赖它的文件。最后会打印模块总数和公理报告数。默认同时运行两个 Lean 进程。若内存紧张，可使用 `--jobs 1`。如需保留全部编译记录并在中断后继续，可用 `--build-dir build` 指定一个可写目录。首次独立复核请选择空目录。Windows 下八站的完整最优区间证明单进程可能使用约 2.3 GiB 内存。

本次发布核验了 936 个 Lean 模块和 129 项公理报告。汇总 CSV 的进程实测约用 2.3 GiB 内存。主要定理的报告只出现 Lean 标准公理 propext、Classical.choice、Quot.sound，部分定理无需任何公理。

| 希望复核的内容 | 命令 |
|---|---|
| 论文定理、六个正文算例和完整附表 | `python verify.py` |
| 仅正文定理和六个示例 | `python verify.py --target MainExamples` |
| 单独验证六十站、这一行涉及的全部布局 | `python verify.py --target Appendix.Row60` |
| 复核附表与 CSV 的逐字符对应 | `python verify.py --target Appendix.Index` |

`--lean` 可指定 Lean 可执行文件的路径。`lean-toolchain` 锁定版本。`build-log.txt` 记录实际编译完成的源文件、输入及依赖的 SHA-256 指纹，以及主要定理的公理报告。归档只含源码、原始 CSV、复现程序、配置和日志。直接复核会重新生成证明对象。

## 阅读证明

| 论文中的结论 | 文件与声明（默认命名空间为 Shortcuts） |
|---|---|
| 加入两条边后的真实最短距离与独立开通的期望收益 | Shortcuts.lean 的 `twoChordShortest`，Separation.lean 的 `independent_objective` |
| 一条捷径的收益公式、最优位置的二次损失和最优端点极限 | GainFormula.lean 的 `singleGain_formula`，EndpointSquare.lean 的 `quadratic_location`，OptimumPosition.lean 的 `optimal_endpoint_limits` |
| 首交的全局最优性与唯一临界值 | FastThreshold.lean 的 `FirstCertificate.before`、`tie`、`after`，NoPower.lean 的 `FirstCertificate.unique_initial` 与 `unique_ratio` |
| 所有充分大规模的存在性及一致界 | UniformRates.lean 的 `uniform_first` |
| 两条佩尔子序列和快子序列的显式公式 | SlowThreshold.lean 的 `slow_orbit_first` 与 `fast_scale`，FastThreshold.lean 的 `fast_orbit_first` |
| 两条子序列的起始站数、端点与跨度比例 | OrbitLimits.lean 的 `first_sizes` 与 `pell_proportions` |
| 快子序列上的极限 28+20√2 | FastLimit.lean 的 `fast_limit` |
| 排除任意统一幂次 | Separation.lean 的 `separated_scales`，NoPower.lean 的 `no_uniform_power` 与 `no_binary_exponent` |
| 任意二进制概率展开的交点前、交点处和交点后比较 | BinaryProbability.lean 的 `before`、`tie`、`after` 与 `constant_row` |
| 有理首交对应的二进制展开 | RationalDigits.lean 的 `rational_prefix` 与 `threshold_has_expansion` |
| 212、1226 站的首交及证书最小裕量 | LargeExamples.lean 的 `first212`、`first1226`，ExactMargins.lean 的 `minimum212`、`minimum1226` |
| 100 站、两条候选单边的精确收益 66975 与 66990 | ExactMargins.lean 的 `five_point_values` |
| 附表的所有布局、数值、分数与空白行 | Appendix/Row04.lean 至 Row60.lean；Appendix/Index.lean 的 `exact_csv` 和 `all_57` |

有限证明使用精确整数。设初始布局为 A，竞争布局为 B。若单线收益合计损失 L、双线同时开通的收益增加 H，则首交在 p=L/(L+H)。证书比较每一个合法布局在 p=0 的约化目标和在交点的目标。由于目标对概率仿射，这两处的比较控制整个临界前区间。在交点后 B 严格超过 A。该证书允许交点处有更多布局并列。

若 0≤p≤1 用无限二进制展开给出，BinaryProbability.lean 取前 k 位得到分母为 2ᵏ 的近似。非严格比较用任意正精度的最终不等式定义，严格比较给出一个正间隔。FastLimit.lean 用对任意精度都有效的有理夹逼证明极限。NoPower.lean 以有理数与实指数 α 的大小关系刻画幂函数比较，并在 3/2 处分两种情况。以上形式化采用整数、有理区间和二进制展开。

一致界的形式化结论为 0<L、0<H、H≤36000n²L 且 nL≤CH，正文中的常数可由此取得。证明采用保守的充分大起点；60 站以下的表格及 212、1226 站都另有各自的有限证明。

## 附表的字段与证书

CSV 从 1 起编号，Lean 顶点从 0 起编号。`S0,T0,initial` 是初始布局的两项收益和边对；`S1,T1,challenger` 是交点上一组竞争布局的收益和边对。最后两列是最简分子与正分母。对于 4、5、6 站，空白表示初始布局在全区间均最优。57 行按 4 至 60 的顺序排列。

以 60 站为例，初始布局是 {(12,48),(13,49)}，收益是 (28362,14601)。另一布局 {(12,48),(14,48)} 的收益是 (28339,14866)，首次追平概率为 23/288。每次筛除候选布局都来自已证明的收益上界。必须精确比较时，使用插边后的两点最短距离。宏给出的压缩距离表必须先通过内核检查，才可用于证明。最后由 `all_57` 将同一份 CSV（含表头、换行和所有字段）与 57 个证明绑定。

PDF 的另一附件含原始枚举和广度优先搜索的 Python 程序。两套核验程序相互独立，运行 Lean 证明无需安装 NumPy。
