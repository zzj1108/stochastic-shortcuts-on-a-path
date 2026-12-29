# 二元双边消去与异常边的端点乘积界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度直径二摩尔图中，偶运输个数为奇数的非边不能随意稀疏分布。我们从双边消去式导出逐边度数乘积约束。证明允许从关联矩阵删行，因而同一估计也能检验从原图截取的局部矩阵。

## 1　对象与问题

对每条非边，取3080个分离三点的剩余运输。以 e 表示其中偶置换数，H 为 e 对二取余所得的图，在原图边和对角填零。B 计 H 的无向边数。以下所称奇表均指 e 为奇数。

原图邻接矩阵 A 的列重为57，两列至多交一次。按第639篇第一节，二元域中有 AHA 为零。第651篇用行空间估计全局边数。本篇固定一条 H 边，考察两个端点的度数如何彼此约束。

## 2　矩形版本

设 T 是一个二元矩阵，列由有限集合 V 标号，行集可与 V 不同。每列至少有 g 个一，两列至多有一个共同的一。J 是 V 上简单图的邻接矩阵，边数 b，且满足

    T J T^t = 0

令 xy 是 J 的边，端点度依次为 k,l，写正部为下标加号。主张

    (g+1-k)_+ (g+1-l)_+ + max(k,l) <= 2b

这里的乘法来自两个不同层次。先数列 y 中能保留对 x 的一次命中的行，再数这些行必须从其他列获得多少重量。

## 3　核距离与可见行

任取 T 的非零核向量，选其支撑内一列。该列中每个一都需另一支撑列在同一行再提供一个一。没有一列能补两个不同位置，因此支撑至少 g 加一。此证明没有使用矩阵对称性。

设 M 等于 TJ。每个 M 行的转置都在 T 的核内。考察列 y 的全部位置。除 y 之外，x 在 J 内的其他 k 减一个邻点每个至多占一个位置。删去所有此类位置，至少剩 g 加一减 k 个。保留行在 M 的 x 列一定为一。

## 4　为何重量不会重复收费

每个保留行是一些 J 行的异或，其中包括 y 行。其重量至少 g 加一，而 y 行只提供 l。因此其余行的重量总和至少为第二个因子。这里使用异或重量不超过输入重量和，允许抵消。

在不同保留行中，同一个其他 J 行不能重复出现，否则相应 T 列会与 y 列交两次。可供分配的总量不超过两倍 b 减 l。于是得到以 l 为附加项的式子，交换端点后取较强者即得主张。

## 5　代入摩尔图

取 T 为 A、J 为 H。若奇表至多449张，不可能有一条边两端度数均不超过28，因为两个因子至少三十，乘积已达900。故所有度大于28的点构成顶点覆盖。这一步不假定 H 非零，也不假定交换修正的符号。

例如一端度为二、总数至多400时，另一端至少46。两端都是二的长圈即使通过行和偶性也无法通过此检验。附表给出各个偶度的双向计算。

## 6　核验边界

Lean 检查距离计费、列表求和与乘积推论。程序在三度和七度的具体图上删行核对位置损失。由原图得到双边消去仍引用第639篇，本文没有将其作为可自动推导的图论公理。

## 截去部分行的实际关联矩阵

两列比较时统计首列独占的行数。

      d    min    low   high   trials
      3      1      1      3      135
      3      2      2      3       90
      3      3      2      3       45
      7      1      4      7     8575
      7      2      4      7     7350
      7      3      4      7     6125
      7      4      4      7     4900
      7      5      5      7     3675
      7      6      5      7     2450
      7      7      6      7     1225

## 四百条边时的端点测试

第三列同时使用两个方向的不等式，末列为等度代价。

      k  forced   min l  equal cost
      2      56      46      3138
      4      54      44      2920
      6      52      44      2710
      8      50      44      2508
     10      48      44      2314
     12      46      42      2128
     14      44      42      1950
     16      42      40      1780
     18      40      40      1618
     20      38      38      1464
     22      36      38      1318
     24      34      36      1180
     26      32      36      1050
     28      30      34       928
     30      28      32       814
     32      26      30       708
     34      24      28       610
     36      22      24       520
     38      20      20       438
     40      18      16       364
     42      16      12       298
     44      14       4       240
     46      12       2       190
     48      10       2       148
     50       8       2       114
     52       6       2        88
     54       4       2        70
     56       2       2        60

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P661.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S661
    theorem distance (g w : Nat) (a : g <= w-1) (p : 1 <= w) : g+1 <= w := by omega
    theorem visible (g k lost active : Nat)
        (total : g <= lost+active) (h : lost+1 <= k) :
        g+1-k <= active := by omega
    theorem localMass (a b d v : Nat)
        (h : d <= a+b) (hv : a <= v) : d-v <= b := by omega
    theorem foldBudget (xs : List Nat) (c : Nat)
        (h : forall  x  in  xs, c <= x) : xs.length * c <= xs.sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have a := h x (by simp)
        have b := ih fun y hy => h y (by simp [hy])
        simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
        omega
    theorem product (g k l b active mass : Nat)
        (a : g+1-k <= active)
        (h : active * (g+1-l) <= mass)
        (j : mass + l <= 2*b) :
        (g+1-k)*(g+1-l) + l <= 2*b := by
      have e := Nat.mul_le_mul_right (g+1-l) a
      omega
    theorem lowPair (k l b : Nat) (a : k <= 28) (c : l <= 28)
        (cap : b <= 449) (test : (58-k)*(58-l)+l <= 2*b) : False := by
      have t := Nat.mul_le_mul (show 30 <= 58-k by omega) (show 30 <= 58-l by 
        omega)
      omega
    #print axioms distance
    #print axioms visible
    #print axioms localMass
    #print axioms foldBudget
    #print axioms product
    #print axioms lowPair
    end S661

