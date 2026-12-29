# 边两端到半距的乘积与稀疏覆盖

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

矩形消去图中，若边数的四倍小于核距离参数的平方，所有度数严格超过半距的点组成一个顶点覆盖。还可逐边保留两端的度数缺口。

## I　矩形消去与小覆盖

取二元矩阵 T，列重至少 g 减一，列对交至多一。简单图 J 的顶点标记这些列，边数为 t，并满足下式。假设的57度摩尔图中，可取 T 为邻接矩阵 A，J 为奇表图 H，g 为58，依据第639篇。

    T J T^t = 0

取一条边，端度 k 和 l 均不超过半距。选根列的 g 减一个位置。每行的 TJ 是核字，非零时至少重 g，因为核字中一列的每次命中都要由不同的另一列配对。

这些行除根以外的输入列不交。零行另需至少 k 个度数单位，且必须在指定邻点处相消，故至多 l 减一行。非零行另需 g 减 k。把较便宜的零行用满并加回根度，得到第691篇的预算。

    2t >= gk+(g-l)(g-2k)
    4t >= g^2+(g-2k)(g-2l)

后一式的两个因子均非负，立刻给出覆盖。距离58且度数都为偶时，低度至多28，所以四倍边数至少3368。若奇表数至多840，覆盖成立，即使平均度提供不了足够信息。

## 核验范围

Lean 用整数恒等式核验局部预算向覆盖判据的转换。矩形的列交条件用于正文的预算推导。

在距离58时逐个固定较小度，另一度穷举至29，分别求局部下界的极值。

## 端点乘积的整数下限

在距离58时逐个固定较小度，另一度穷举至29，分别求局部下界的极值。

     k    low partner    min edges    max edges
     1              1          841         1625
     2              2          841         1570
     3              3          841         1517
     4              4          841         1466
     5              5          841         1417
     6              6          841         1370
     7              7          841         1325
     8              8          841         1282
     9              9          841         1241
    10             10          841         1202
    11             11          841         1165
    12             12          841         1130
    13             13          841         1097
    14             14          841         1066
    15             15          841         1037
    16             16          841         1010
    17             17          841          985
    18             18          841          962
    19             19          841          941
    20             20          841          922
    21             21          841          905
    22             22          841          890
    23             23          841          877
    24             24          841          866
    25             25          841          857
    26             26          841          850
    27             27          841          845
    28             28          841          842
    29             29          841          841

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P701.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S701
    theorem splitCost (g k l t : Int)
        (h : g*k+(g-l)*(g-2*k) <= 2*t) :
        g*g+(g-2*k)*(g-2*l) <= 4*t := by
      have e : g*g+(g-2*k)*(g-2*l) = 2*(g*k+(g-l)*(g-2*k)) := by
        have twice : forall  x : Int, 2*x=x+x := by intro x; omega
        simp only 
        [twice,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_comm l 
        g,Int.mul_comm k l, Int.mul_comm k g]
        omega
      omega
    theorem cover (g k l t : Int)
        (h : g*k+(g-l)*(g-2*k) <= 2*t) (s : 4*t < g*g) :
        g < 2*k  \/  g < 2*l := by
      have e := splitCost g k l t h
      by_cases a : g < 2*k
      * exact Or.inl a
      by_cases b : g < 2*l
      * exact Or.inr b
      have p := Int.mul_nonneg (show 0 <= g-2*k by omega) (show 0 <= g-2*l by 
        omega)
      omega
    #print axioms splitCost
    #print axioms cover
    end S701

