# 交换矩阵在五圈上的单项消去障碍

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

研究围长五、直径二的 d 正则摩尔图上的实矩阵。若一个矩阵与赋号邻接矩阵交换，则其非边支撑满足一个局部度和下界。证明只需在一条二步路旁找到一条干净的参照路，无需假定支撑之外连通。

## 1　局部支撑定理

设 G 仅在原图边上取正负一，其余为零，转置等于自身或其相反数。设 Q 对称且与 G 交换。令 R(v) 为 v 在 Q 中非零的非边伙伴集合，S 为所有非空行的点集，这里的行只计非边。允许将 S 扩大。记 q(x) 为 x 在 S 中的邻点数，r 为 R(v) 的大小。

取 u 属于 R(v)，共同邻点为 c。若 v 的每个外部邻点 w 都满足下列第一行，则第二行成立。

    d - q(w) >= 3        d - q(w) > r
    q(u) + q(v) + r >= d + 2 [c in S]

方括号为示性数。原图非边支撑的值可有两种符号。结论与绝对值大小无关。

## 2　参照路如何消去边值

对有向边 ab 记比值 h(a,b) 为 Q 与 G 对应项之比。对二步路 a,w,b 展开交换式。因为共同邻点唯一，普通边项的差与其余两组非边项相抵。对角项不出现。

    G(aw)G(wb)(h(aw)-h(wb))
      sum_{i in R(b) cap N(a)} G(ai)Q(ib) - sum_{j in R(a) cap N(b)} Q(aj)G(jb)

若 a,b 都在 S 外，右边为零。任取 w 的两个外部邻点，用第三个外部邻点作共同起点，分别到达二者，得 w 发往二者的比值相等。这一步兼容反对称情形。

现在让 w 是 v 的外部邻点。每个伙伴至多邻接 w 的一个邻点，否则产生四圈。因为外部邻点数严格超过 r，存在外部邻点 y 不邻接任何伙伴。沿 v,w,y 得 h(v,w) 等于公共比值。

## 3　排除恰好一次命中

对另一个外部邻点 z，再沿 v,w,z 展开。左边为零，第一和也为零。因此 z 若邻接 u，则必邻接 R(v) 中另一点。仅有一项时，它是一个非零实数与一个单位的乘积，无法消失。

若各项绝对值不等，这个条件还可加强。假如某一项的绝对值超过同一 z 处所有其他项绝对值之和，三角不等式同样给出矛盾。单项版本只需支撑信息，适用于后面的离散计数。

## 4　逐条五圈计费

令 z 遍历 u 除 c 外的邻点。它与 v 不邻，否则成为第二个中心。相应共同邻点 w 不同于 c，否则有三圈。不同 z 的 w 互异，否则与 u 构成四圈。因此得到 d 减一条五圈 v,w,z,u,c。

其中 z 在 S 内的至多 q(u) 减去 c 的示性数。对 w 同理。剩下每个 z 都要另一伙伴，而每个其他伙伴至多与 u 共有一个邻点。于是

    d - 1 <= q(u) + q(v) - 2 [c in S] + r - 1

即得所述结论。即使 v 无外部邻点，计费仍成立，因所有 w 已在 S 中。

## 5　应用到副本权重

设 d 为57，非边上的 Q 正好支撑在彼得森副本所用的非边上，S 取副本并集。此时 c 属于 S。若所有非边重数为偶，第642篇给出并图最小度至少四。外点 w 的每个内部邻点连同四个并图邻点占据五个位置，不同组由无三圈四圈而互异。

    5q(w) <= size(S)

若支撑至多160且 r 至多24，外部度至少25，得到 q(u) 与 q(v) 之和至少35。此应用需要交换矩阵，单凭非边重数为偶不能直接使用。

## 6　复核

Lean 检查共同入边推理、单项矛盾、空位与计费。程序在三度、七度图上对每条非边重建五圈匹配。矩阵展开与支撑解释由正文证明。

## 一组五圈

使用七度样本，末列是 w 与 u 的共同邻点数。

      v   w   z   u   c    codeg
      2   3   4   0   1      1
      2  27  25   0   1      1
      2  32  30   0   1      1
      2  37  35   0   1      1
      2  42  40   0   1      1
      2  47  45   0   1      1

## 单次命中与空位

给定伙伴数，显示可用的外点度上限和中心在支撑内时的度和门槛。

      r    max(q)    min(qsum)      tests
      2        54           57        110
      4        52           55        212
      6        50           53        306
      8        48           51        392
     10        46           49        470
     12        44           47        540
     14        42           45        602
     16        40           43        656
     18        38           41        702
     20        36           39        740
     22        34           37        770
     24        32           35        792
     26        30           33        806
     28        28           31        812
     30        26           29        810
     32        24           27        800
     34        22           25        782
     36        20           23        756
     38        18           21        722
     40        16           19        680
     42        14           17        630
     44        12           15        572
     46        10           13        506
     48         8           11        432
     50         6            9        350
     52         4            7        260
     54         2            5        162
     56         0            3         56

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P644.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S644
    theorem commonOutgoing {V : Type} (W : V  ->  Prop)
        (e : Int) (r : V  ->  Int)
        (rule : forall  x y, W x  ->  W y  ->  x != y  ->  e * r x = r y)
        (third : forall  x y, W x  ->  W y  ->  x != y  -> 
           exists  z, W z  /\  z != x  /\  z != y) :
        forall  x y, W x  ->  W y  ->  r x = r y := by
      intro x y a b
      by_cases h : x = y
      * rw [h]
      obtain <z,c,d,f> := third x y a b h
      exact (rule z x c a d).symm.trans (rule z y c b f)
     
    theorem oneError (a b c g err : Int) (unit : g = 1  \/  g = -1)
        (clean : a = b) (equal : b = c) (test : g*(a-c) = err)
        (nz : err != 0) : False := by
      rcases unit with h|h <;> rw [h] at test <;> omega
     
    theorem cleanSlot (d q r hit : Nat) (small : q + r < d)
        (bound : hit <= r) : hit < d-q := by omega
     
    theorem blocked (d qv qu r badZ badW dup : Nat)
        (exhaust : d-1 <= badZ + badW + dup)
        (u : badZ + 1 <= qu) (v : badW + 1 <= qv)
        (p : dup + 1 <= r) : d + 2 <= qu + qv + r := by omega
     
    theorem generalBound (d qv qu r a b c : Nat)
        (h : d-1 <= a+b+c)
        (i : a <= qu) (j : b <= qv) (k : c+1 <= r) :
        d <= qu+qv+r := by omega
     
    theorem degree57 (s r qv qu : Nat) (exterior : 5 * (57-r) <= s  \/ 
        59 <= qv + qu + r) (small : s <= 160) (low : r <= 24) :
        35 <= qv+qu := by omega
    #print axioms commonOutgoing
    #print axioms oneError
    #print axioms cleanSlot
    #print axioms blocked
    #print axioms generalBound
    #print axioms degree57
    end S644

