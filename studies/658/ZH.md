# 方向圈上的邻域矩形与三轮支撑压缩

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

在假设的57度直径二摩尔图上，若奇修正表至多六张而方向矩阵非零，则彼得森副本数 P 至少53。我们证明五圈和六圈两种情形都迫使至少162个不同顶点的奇偶列非零且不受奇修正干扰。

## 1　误差项中的整块一

沿用第655篇，H 为偶运输计数模二，Z 为副本重数模二，R 为奇修正，D 为方向图。D 为长度五或六的单圈，顶点集记为 C。H 的活动顶点集记 U，大小 u。令 A 为原图邻接矩阵。

    H = Z + R        H + AH + HA = (I+A)D(I+A)

对每个圈点 i，取 X(i) 为只接触这一圈点的圈外邻点，另删去 R 的全部端点。各组不交。五圈时任何圈外点至多接触一圈点，55个外邻点至多因拆分角失去一个。六圈时两圈点若共有圈外邻点，只能是对径点，且最多有一个这样的邻点。此时所有 R 端点在圈内。

所以每组至少54点。若 ij 是圈边，则在对应两组的直积上，右侧矩阵逐项为一，因为两个闭邻域在圈上各自仅留一个位置。

## 2　从矩形到顶点覆盖

若有 x 属于 X(i) 且 y 属于 X(j) 都不在 U，则 H 的相应行列均零，左侧在 xy 为零，矛盾。因此每条圈边至少有一端的整组在 U 内。这些端点构成圈的顶点覆盖。每点至多覆盖两边，所以至少三组全部活动。

    size of three full groups >= 3(54) = 162

每个这样点都在 R 端点之外，H 列就是 Z 列。因此它确实在某个副本内。更一般地 R 至多六个端点，因为 R 是六边偶度图。故 u 至多十倍 P 加六。

## 3　误差项给内部度造成的损失

取 U 中未受奇修正影响且经过至多三个副本的点 x，其 H 列支撑 B 至多十八点。对 b 属于 B 且在圈外，考察 b 在 U 外的邻点 y。若 y 不在 C 的闭邻域并中，误差项第 y 行为零，故 y 必接触 B 中另一点。这样的邻点至多十七个。

对每个圈点 j，b 的邻域与 j 的闭邻域至多交一点。相邻时只有 j，不邻时只有唯一中心。因此最多再损失六个，得到

    degree_U(b) >= 57-17-6 = 34

取上述各列支撑的并，去掉圈点，记为 W，大小 w。第650篇的负荷论证可用于 U 中去掉圈点、R 端点及 W 后的所有点。每个低次计价点的保留远点仍在 W 或圈上。

    u <= 3P+w+12       162 <= 3P+w

第二式只在三组全活动点计价，因已删去圈点和奇修正端点，无需再扣十二。

## 4　迭代收紧

反设 P 至多52，则 u 至多526。任取 j 个 W 点，它们在 U 内的邻域并至少为34倍 j 减去 j 取二。依次代入

    j=24     816-276 = 540 > 526      w <= 23      u <= 191
    j=7      238-21  = 217 > 191      w <= 6       u <= 174
    j=6      204-15  = 189 > 174      w <= 5

每次用的是任取 j 个成员的子族，不需要二次下界在 j 的全部范围单调。现在三个全活动组的计价给出162至多为156加五，矛盾。

## 5　限制与核验

结论允许偶数修正任意存在。圈来自奇修正的方向矩阵，未把原图中任意一个五圈当作异常。Lean 核验矩形冲突、覆盖容量和三轮整数界。程序枚举两种圈的所有顶点覆盖，并独立迭代支撑界。

## 方向圈的所有顶点覆盖

位掩码按循环顺序，末列假设非圈高内部度点至多六。

      n   mask  chosen   points  price
      5     11      3      162       52
      5     13      3      162       52
      5     15      4      216       70
      5     21      3      162       52
      5     22      3      162       52
      5     23      4      216       70
      5     26      3      162       52
      5     27      4      216       70
      5     29      4      216       70
      5     30      4      216       70
      5     31      5      270       88
      6     21      3      162       52
      6     23      4      216       70
      6     27      4      216       70
      6     29      4      216       70
      6     31      5      270       88
      6     42      3      162       52
      6     43      4      216       70
      6     45      4      216       70
      6     46      4      216       70
      6     47      5      270       88
      6     53      4      216       70
      6     54      4      216       70
      6     55      5      270       88
      6     58      4      216       70
      6     59      5      270       88
      6     61      5      270       88
      6     62      5      270       88
      6     63      6      324      106

## 收缩迭代

固定候选副本数，按容积与计价顺序逐次更新。

      P      u     w  capacity
     30    105     3        93
     31    108     3        96
     32    111     3        99
     33    114     3       102
     34    117     3       105
     35    120     3       108
     36    123     3       111
     37    126     3       114
     38    130     4       118
     39    133     4       121
     40    136     4       124
     41    139     4       127
     42    142     4       130
     43    145     4       133
     44    148     4       136
     45    151     4       139
     46    154     4       142
     47    157     4       145
     48    161     5       149
     49    164     5       152
     50    167     5       155
     51    170     5       158
     52    173     5       161
     53    176     5       164
     54    179     5       167
     55    182     5       170
     56    185     5       173

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P658.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S658
    theorem privateEntry (h ah ha : Bool)
        (e : (h ^^ ah ^^ ha) = true)
        (x : h = false  /\  ha = false)
        (y : ah = false) : False := by simp [x.1,x.2,y] at e
     
    theorem cover (l r : Nat) (n : 5 <= l)
        (x : l <= 2*r) : 3 <= r := by omega
     
    theorem capacity (u p : Nat) (h : u <= 10*p+6)
        (k : p <= 52) : u <= 526 := by omega
     
    theorem firstHub (u : Nat) (h : u <= 526)
        (j : 24 * 34 <= u + 276) : False := by omega
     
    theorem bootstrap (u p w : Nat) (a : w <= 23)
        (b : u <= 3*p+w+12) (c : p <= 52) : u <= 191 := by omega
     
    theorem secondHub (u : Nat) (h : u <= 191)
        (j : 7*34 <= u+21) : False := by omega
     
    theorem privatePrice (p w : Nat) (a : w <= 5)
        (b : 3*54 <= 3*p+w) : 53 <= p := by omega
     
    theorem secondPass (p u : Nat) (h : p <= 52)
        (j : u <= 3*p+23+12) : u <= 191 := by omega
     
    theorem finalPass (p w : Nat) (a : w <= 6)
        (b : 3*54 <= 3*p+w) : 52 <= p := by omega
    theorem thirdPass (p u : Nat) (a : p <= 52) (b : u <= 3*p+6+12) (j : 6*34 <= 
        u+15) : False := by omega
    #print axioms thirdPass
    #print axioms privateEntry
    #print axioms cover
    #print axioms capacity
    #print axioms firstHub
    #print axioms bootstrap
    #print axioms secondHub
    #print axioms privatePrice
    #print axioms secondPass
    #print axioms finalPass
    end S658

