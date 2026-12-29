# 逐点删除后的短支撑分类与度数下界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

我们给出对任意删除集有效的二元稀疏性判据。在剩余支撑较短时，图必须完全二部或完全三部。在较长时，把最小度点的全部邻点共同计费，可比只检查一条边得到更大的最大度下界。

## 1　删除顶点时也要删除行

令 H 为奇表图，满足第639篇的 AHA 为零。删去任意 w 个顶点 W，取剩余诱导图并省略孤点，记为 J。只在不邻接任何 W 点的行上保留原图邻接 A，列限制为 J 的活动点，所得矩阵为 T。

    T J T^t = 0       g=58-w

被删列在保留行上全零。每一保留列与任何被删列至多交一次，故列重至少 g 减一。第661篇给出 T 的核距离至少 g，且剩余图每条边满足该篇的乘积式。此时度数未必为偶。

## 2　短支撑的完整形状

设 J 非空，有 s 个活动点、t 条边，最大度 L。T 的核维数为 q。转置像的余维为 q，J 将该像送入核，因此 J 的秩至多二倍 q。若有两个独立核字，将两字及其和的重量相加，每个坐标贡献零或二。

    s >= g        2s < 3g  implies  q=1

短支撑下 J 由非零边的二阶主子式知秩恰二。取这一边的两行作基。每点在这两行中读得非零二位标号，否则整列为零。任意两点的邻接值等于两标号的二阶行列式，这是由基行在所选两列上互换单位坐标直接得到的。

故异类全连，同类全不连。取最小非空类大小 a，则 L 等于 s 减 a，且所有穿过该类的边有 aL 条。无论两类还是三类都有

    2L >= g        t >= L(g-L)

## 3　长支撑的最轻邻点

若二倍 s 至少三倍 g，取最小正度 d 的点，在其所有邻点中取最小度 l。至少 d 个点度数不小于 l，其余点至少为 d。将这个总量约束与对应一条边的乘积式合并。

    d <= l <= L       d(ceil(3g/2)-d+l) <= 2t
    (g-d)_+ (g-l)_+ + l <= 2t

例如 g 为58、t 至多720时，短支撑迫使 L 至少40，长支撑给出至少26。两支取小即得删除一步时可保证的边数损失。

## 4　复核

Lean 核验两独立字计费、非空类的度数算术与长支撑不等式。程序直接枚举分部大小及两种支撑下的候选值。删行、秩和标号论证在正文中给出。

## 两种支撑下的度下界

短支撑用分部图，长支撑直接枚举最小度与其最轻邻点。

      g     b   short    long     d   floor
     39   200      33      29     2      29
     39   400      20      11    11      11
     39   600      20       5     4       5
     39   720      20       2     1       2
     42   200      37      33     2      33
     42   400      28      17    11      17
     42   600      21       8     7       8
     42   720      21       5     4       5
     45   200      40      37     1      37
     45   400      33      24     9      24
     45   600      23      11    11      11
     45   720      23       8     7       8
     50   200      46      43     1      43
     50   400      40      32     8      32
     50   600      30      16    16      16
     50   720      25      13    12      13
     55   200      52      49     1      49
     55   400      47      40     5      40
     55   600      40      28    12      28
     55   720      34      18    17      18
     58   200      55      52     1      52
     58   400      50      44     4      44
     58   600      45      34    10      34
     58   720      40      26    14      26

## 三类标号的有限核对

表中三类均非空。两类情形另行核对。

       s   triples    min sum    min cost
       3        1          2           3
       4        1          3           5
       5        2          4           7
       6        3          4           9
       7        4          5          11
       8        5          6          13
       9        7          6          15
      10        8          7          17
      11       10          8          19
      12       12          8          21
      13       14          9          23
      14       16         10          25
      15       19         10          27
      16       21         11          29
      17       24         12          31
      18       27         12          33
      19       30         13          35

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P675.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S675
    theorem support (g a b c s : Nat)
        (first : g <= a) (second : g <= b) (sum : g <= c)
        (slots : a+b+c <= 2*s) : 3*g <= 2*s := by omega
    theorem short (g a b c l t : Nat) (sm : a <= b) (ord : b <= c)
        (dist : g <= a+b+c) (deg : l=b+c)
        (size : t=a*b+a*c+b*c) :
        g <= 2*l  /\  l*(g-l) <= t := by
      have u := Nat.mul_le_mul_right l (show g-l <= a by omega)
      have e : a*l = a*b+a*c := by rw [deg,Nat.mul_add]
      rw [e] at u
      rw [Nat.mul_comm l]
      omega
    theorem large (s g d l total : Nat) (hs : 3*g <= 2*s)
        (u : d <= s) (a : d*(s-d) + d*l <= total) :
        d*((3*g+1)/2-d+l) <= total := by
      have f := Nat.mul_le_mul_left d (show (3*g+1)/2-d <= s-d by omega)
      rw [Nat.mul_add]
      omega
    theorem neighborCost (g d l cap : Nat)
        (b : (g-d)*(g-l)+l <= 2*cap) (a : l <= g) :
        (g-d-1)*(g-l) <= 2*cap-g := by
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    theorem capStep (t u v loss : Nat) (a : u <= t)
        (b : loss <= v) (j : v <= u) :
        u-v <= t-loss := by omega
    #print axioms support
    #print axioms short
    #print axioms large
    #print axioms neighborCost
    #print axioms capStep
    end S675

