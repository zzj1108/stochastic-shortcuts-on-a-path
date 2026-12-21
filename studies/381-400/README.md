# 57 度摩尔图的真实匹配与形式解 · 第 381–400 篇

Zijia Zhang · 2026 年 12 月 21 日 · 未经同行评审的中英文研究工作稿。ChatGPT 协助研究、写作及形式化。

## 主结论和条件

设存在 57 度直径二摩尔图。给 3250 个根分别编号，每根再给邻点独立编号。分支三角形指沿三支间匹配走一圈的运输，其奇偶是一位置换符号。原图没有三圈。

- 第 381–384 篇比较两套标号匹配。若同一根的三角符号不同，在共同根树上无论怎样调整支内叶标号，至少 741 个叶邻域不同。
- 第 385–389 篇研究删去被测三支后其余 3024 个叶子的邻接矩阵 V。真实运输为奇当且仅当 I−V 在 59 元域上秩为奇。另有 det(6I+V)^30 模 61 等于运输符号的相反数。第 388 篇的最小性只涉及单次固定点求值对全部抽象无不动点循环型的解码。
- 第 390–397 篇先计数真实匹配，再允许任意换图和重排根与局部分支。第 393 篇给出均匀形式数组落入真实集合的比例上界。这个比例不能解释为图存在的概率。
- 第 398–400 篇允许指定任一根的整张相容三角表，包含照抄真实根表的情形。在该条件下至少 2^2491155 张形式表与每张真实表相差至少 7000000 位，且其余每根的奇三角形数均在 14250 至 15010 之间。即使任删一千根并放宽对应规则，仍相差至少 684001 位。证明给出数量下界，没有逐一列出这些数组。

形式解指满足第 364 篇所列线性方程的数组。实际图若存在，仍给出一个这样的解。以上结果没有判定图的存在性，也没有证明任意指定的符号模式都不可实现。

## 书面依赖与形式化范围

[第 380 篇时的系列目录](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/60a0dda6eedd55f873896a2be19047a45b6760db/README.md) 收录所用前置稿。第 306 篇给出八支补全，第 309 篇给出删支谱传递，第 352、359、364–366、374 篇给出跨根方程和维数，第 369–372 篇给出覆盖、投影与矩论证。第 393 篇还列出不用八支补全的较弱版本。前置工作和本轮书面证明仍需独立审查，尚未作完整新颖性检索。

| 篇号 | Lean 核验内容 | 书面证明及其他依赖 |
|---|---|---|
|381|短路公理下的边界注入与列表计数|摩尔图满足短路公理|
|382|失度分支、最小规模与二元换名|两层计数及等号图结构|
|383|非整块的代价和归纳|隐藏邻域到块覆盖的对应|
|384|整数二阶矩、预算与端点|覆盖集和停止集的构造|
|385|谱重数、逐圈反演步与截断|主子式传递和迹生成式|
|386|逆映射、闭合消去和核维数的推论|分块及环的差分方程|
|387|模 61 乘法、因子和 55 项有限表|环行列式和谱传递|
|388|模 59 全表碰撞与分拆参数|较小素数的阶论证，Python 穷举复核|
|389|四面相消、多数与临界计数|投票组不交，Python 全表核对|
|390|匹配单射、记录分离与预算|路径构造和随机揭示分布|
|391–392|两个 128 项整数幂上和|分支权重、凹性与八支补全|
|393–395|阶乘预算、维数、投影与比例|同构类计数、均匀纤维与并集界|
|396–397|任意半径的球体递推与两组预算|同步读法的坐标基与概率解释|
|398|支撑界与矩递推求值|面族分类，Python 双重枚举|
|399|多项式界、边际权重与矩相等|联合分布的构造|
|400|短覆盖、条件投影、维数和事件合并|线性像、条件分布和计数模型|

Joint400.count 接受维数、总样本量、矩给出的坏样本质量界及两条清分母后的并集计数等明确假设。它调用两条距离估计，把球体积递推、整数幂及指数预算合成比例与数量结论。它没有从图的定义端到端推导全部输入。

## 复现

解压后运行 `sh replay-all.sh`。环境为 Lean 4.19.0、Python 3.10 或更新版本、POSIX shell、sha256sum 和 diff。无需 Mathlib。每篇含中英文正文、PDF、Main.lean、日志和单篇复现包。单篇可运行 `sh replay.sh`。联合脚本由 Joint/assemble.py 读取 391–400 的定义与定理，加入 Joint/Bridge.lean，逐字核对 Combined.lean 后重新编译。单篇与联合日志都逐次比对。

## English guide

These bilingual working papers are conditional on a degree-57 Moore graph of diameter two. They have not been peer reviewed. The formal system is the one in Study 364. Studies 381–389 test actual matching data through changes of neighborhoods and spectra after deleting three branches. Studies 390–397 bound the number of genuine tables even after relabeling. Studies 398–400 combine moment estimates with distance bounds. One can prescribe a complete compatible local table while retaining at least 2^2491155 formal arrays at distance at least 7000000 from every genuine array. The existence question remains open.

Run `sh replay-all.sh` in the extracted archive with Lean 4.19.0, Python 3.10 or later, a POSIX shell, sha256sum and diff. Each study states what is checked by Lean. Joint400.count combines integer ball estimates with explicit dimension, moment and union-count assumptions. Geometric, spectral and probability arguments remain partly in the manuscripts. Neither the complete proofs nor novelty have been independently certified.
