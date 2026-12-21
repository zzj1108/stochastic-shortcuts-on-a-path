# 57 度摩尔图研究稿 354–363

Zijia Zhang · 2026 年 12 月 21 日 · 未经同行评审。ChatGPT 协助研究、写作与形式化。

## 阅读指引

假定存在一个 57 正则、直径二的摩尔图，阶为 3250。每个顶点可选作根。根的 57 个邻点各自带有 56 个第二层顶点。不同支之间有完美匹配。沿三个分支走一圈得到置换，若为奇则计一个带根的奇三角形。每个根按无序三元组计数。这些三角形在分支之间，原图本身没有三圈。

本组给出两个主要限制。五边形检验矩阵 L 的二元秩在 45170 至 89375 之间。若某处出现奇运输，则至少四个根活跃，全图至少有 2300 个带根奇三角形。两条限制都没有证明原图存在或不存在。尚未确定能否出现所有根均不活跃的情况。后一计数也没有给出上界。

相关前置结果见 [第 352 篇](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/71a067a97c344ec07e7dfcaadce7f9c19f4b2e60/papers/352.md) 和 [第 353 篇](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/71a067a97c344ec07e7dfcaadce7f9c19f4b2e60/papers/353.md)。第 352 篇的跨根矩阵恒等式是第 359、360、362 篇的关键前提。第 353 篇的五边形公式和重量下界用于第 354、355 篇。

## 每篇的证明范围

| 篇号 | 亮点 | Lean 核验的主要环节 | 由书面证明承担的关键步骤 |
|---|---|---|---|
| 354 | 检验行数从 5187000 缩到 1154440 | 割表示、常值传播、限制与维数算术 | 特征多项式降模、边标号矩阵展开 |
| 355 | rank L ≥ 45170 | 维数预算链、尾段和总界 | 双支满投影和逐支读取模型 |
| 356 | 互补路径秩之和至少 1728 | 奇偶恒等式、局部展开、维数推论 | 商空间非退化、全局辛表示 |
| 357 | 无三四圈的商图约束 | 消元、整数参数、奇偶 | 块乘积、均衡性及谱重数 |
| 358 | 非零解的路径秩至少六 | 标签传递、唯一中介推论、奇偶矛盾 | 几何分区、商图的图论假设 |
| 359 | 由五圈符号恢复奇三角形 | 仿射消元、配对及维数 | 逐五圈展开和形式符号重建 |
| 360 | 活跃根至少四个，若有 | 不交时的核、三项矛盾、四项秩约束 | 核向量重量、邻域相交和像分解 |
| 361 | 局部锐界与取等结构 | 度余量、极值参数、割界和整数余数 | 切换最小性与三元组双计数 |
| 362 | 小于 2300 则秩二 | 总计数归纳、秩预算与支撑算术 | 合并矩阵、秩损失模型和全迷向性 |
| 363 | 若有奇运输，合计至少 2300 | 中心数、两种邻接计数和最终排除 | 秩二分解、邻域扩张与代表边的几何关系 |

## 复现

需要 Lean 4.19.0、Python 3.10 或更新版本、NumPy、POSIX shell、sha256sum 和 diff。解压后在本目录运行以下命令。

    sh replay-all.sh

每篇目录内有双语正文、PDF、Lean 文件、构建日志、哈希清单和独立复现包 proof.zip。另有六篇附 Python 检验，涉及小图、数值界、有限几何或分类参数。脚本不会构造 57 度实例。单篇也可进入相应目录运行 sh replay.sh。

Joint/Bridge.lean 把第 361–363 篇的数值论证接起来。Joint/assemble.py 直接读取这三份 Main.lean 的定义和证明并附加 Bridge.lean，所得结果必须与 Combined.lean 一致。Joint.totalLower 的前提包括局部计数、活跃根下界、秩损失、支撑界和秩二时的邻接数据。Lean 从这些前提出发推导总数下界。将任意假想摩尔图映射到这些数据仍需审查正文。正文全部定理尚未端到端形式化，亦未作完整新颖性审查。

## English guide

These ten working papers assume a degree-57 Moore graph of diameter two. Studies 354–358 examine the pentagon test and its solution space. Study 359 recovers local signs. Studies 360–363 show that any odd transport forces at least four active roots and at least 2300 rooted odd branch triangles. No existence decision follows.

Run sh replay-all.sh with Lean 4.19.0, Python 3.10 or later, NumPy, sha256sum, diff and a POSIX shell. Every directory contains English and Chinese manuscripts, PDFs and standalone Lean sources. Six also include Python checks. The joint theorem combines the counting arguments in Studies 361–363 from explicit local, rank and geometry hypotheses. The graph-theoretic derivation of those hypotheses remains a written argument. Formal verification is partial. These papers have not been peer reviewed.
