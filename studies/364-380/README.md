# 57 度摩尔图研究稿 364–380

Zijia Zhang · 2026 年 12 月 21 日 · 中英文研究工作稿，未经同行评审。ChatGPT 协助研究、写作与形式化。

## 核心结论与限制

本组以假设存在 57 度直径二摩尔图为前提。根的每个邻点标记一支 56 个叶子。沿三支间的完美匹配闭路走一圈得到置换。若该置换为奇，计一个带根奇三角形。每个根的三元组按无序计数。T 表示 3250 个根的总数。原图没有三圈。

- 第 364–372 篇给出现有线性奇偶方程的适用范围。在任一假想图上，这些方程允许某个形式解的总数至少为 47,562,132。这个数只描述方程的解，不能当作真实置换的计数。要得到排除奇运输的上界，必须加入更多信息。
- 第 373–374 篇将五边形检验的二元秩区间缩至 46,623 至 89,375。该矩阵的秩与路径秩有不同定义。
- 第 375–380 篇把 T 非零时的必要下界提高至 3,022。第 368 篇给出最后的偶数取整。仍未排除 T 为零，亦未解决图的存在性。

前置研究稿可在 [系列目录](https://github.com/zzj1108/stochastic-shortcuts-on-a-path/blob/76e3392db1d4fcec9497a91dee54a97a8db91cc5/README.md) 阅读。第 352、353、359 篇给出跨根方程。第 355 篇给出前两次投影维数与逐支读取方案。第 360–363 篇给出活跃根、切换、矩阵合并及双中心论证的基础。

## 按篇查看证据

| 篇号 | 研究内容 | Lean 主要核验部分 | 依赖书面推导的关键点 |
|---|---|---|---|
| 364 | 边标号到形式解的提升 | 二元消去、提升逻辑与计数 | 五圈关联与单边分类 |
| 365 | 唯一分解 | 余项、投影恢复和唯一性 | 矩阵与局部行和的关系 |
| 366 | 有向边满投影 | 行列分解、常值传播、维数 | 对偶化及三步路计数 |
| 367 | 三角数组内积 | 交错积、二元消去和维数 | 伴随与偶度割的识别 |
| 368 | 总数模四 | 同余、极化和归纳 | 主子式及图计数 |
| 369 | 十九阶矩 | 覆盖、四面消去和数值 | 匹配重叠和概率分布 |
| 370 | 双根联合分布 | 正则度传递、分量数与秩 | 网格模型、交空间 |
| 371 | 所有根同时接近半数 | 支撑规模、六阶矩数值和端点 | 极小族分类和期望 |
| 372 | 指定一根后的延拓 | 局部重构、覆盖界和取整 | 条件分布、非零方差 |
| 373 | 三支向量分类 | 支撑均衡、整除与维数 | 见证点、字符求和 |
| 374 | 秩下界 | 逐步投影预算与维数链归纳 | 选择投影、旧重量界 |
| 375 | 低余量切换代表 | 度数排除、星中心数、总预算 | 度数不等式与星结构 |
| 376 | 短支撑 | 取整和、投影与邻域排除算术 | 最小字删除、邻域外见证 |
| 377 | 低度行延拓 | 正交分解的推论、重量和计数 | 子空间分解与泛函基 |
| 378 | 中心集合 | 非边预算、中心数、交错积展开 | 列的支撑和非边对应 |
| 379 | 合并坐标的秩损失 | 秩预算、重行缩短与末端计数 | 受损坐标、局部秩与连通性 |
| 380 | 至少 3022 | 双中心计数、例外、最终偶数化 | 秩二标签、最短路几何 |

## 复现

在解压后的主目录运行以下命令。需要 Lean 4.19.0、Python 3.10 或更新版本、NumPy、POSIX shell、sha256sum 和 diff。

    sh replay-all.sh

各编号目录含中英文正文和 PDF、Lean 源码、构建日志及独立复现包。单篇可进入该目录运行 sh replay.sh。第 366、371、374、380 篇附 Python 数值或小图检验。

Joint/assemble.py 从第 375–380 篇的 Main.lean 合成定义和命题，再加入 Joint/Bridge.lean。重建文件须与 Joint/Combined.lean 一致。Joint380.total 从明确输入的几何和计数假设推出 T 至少为 3022。假设包括正的活跃根数下界、T 的偶性、局部度数计数、短支撑和投影条件、重行结构及秩二情形的邻接条件。脚本会重编译并对照日志。正文没有全部端到端形式化，也没有完成独立同行评审或新颖性检索。

## English guide

These working papers assume a degree-57 Moore graph of diameter two. Studies 364–372 show why the linear parity equations alone permit many odd triples. A formal solution need not arise from actual matching permutations. Studies 373–374 raise the pentagon-test rank lower bound to 46,623. Studies 375–380 prove that any odd closed transport would force at least 3,022 rooted odd branch triples. The existence problem remains unresolved.

Run sh replay-all.sh using Lean 4.19.0, Python 3.10 or later, NumPy, sha256sum, diff and a POSIX shell. Joint380.total combines the numerical deductions from Studies 375–380 under explicit rank, graph and counting inputs. Individual manuscripts specify the division between Lean checks and written arguments. The project has not undergone peer review.
