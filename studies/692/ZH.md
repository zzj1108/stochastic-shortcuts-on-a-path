# 一个与支撑长度无关的最大度定理

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

对满足矩形消去的非空剩余图，若四倍边数小于距离参数的平方，最大度严格超过半距并满足显式线性下界。该结论同时处理短支撑与长支撑，可直接用于连续删点。

## 1　假设与定理

在二元域取零对角对称矩阵 J，视为有 t 条边的非空图。T 的列与活动顶点对应，列重至少 g 减一，任意两列最多交一次，且下式成立。取 g 至少三，L 为最大度。

    T J T^t = 0
    4t < g^2  ==>  2L > g,    (g-2)L >= g(g-1)-2t

对57度摩尔图奇表删去 w 点，第691篇给 g 为58减 w。这一定理只在剩余图非空时给出下一步，空图则已得到覆盖。

## 2　半距以内的平方障碍

把第691篇的根选为最大度点，任选一个邻点。其度至多 L，所以相消行数至多 L 减一。若二倍 L 不超过 g，局部下界化为

    2t >= gL+(g-L)(g-2L) = L^2+(g-L)^2
    4t >= g^2+(g-2L)^2

这与严格稀疏条件矛盾。严格性不可删。偶数 g 时，取 T 为完全图的无向边点关联矩阵，J 为平衡完全二部图。T 消去全一字，J 可写成全一字与一侧指示字的两个外积之和，因此矩形消去成立且达到等号。

## 3　半距以外的直线

此时相消行耗费 L，非相消行耗费至少 g 减 L，故统一使用较小的后者。即使 L 大于 g，放松为有符号下界也合法。加回根的度得到

    2t >= L + (g-1)(g-L) = g(g-1)-(g-2)L

例如 g 为58、t 至多820时，右侧迫使最大度至少30。若 t 至多720，则至少34。第二个例子超过第675篇分支合并后给出的26。

## 4　计算边界

Lean 从相消数的两个限制同时推出严格半距与整数直线。附表以允许的相消数直接取极小值，越过半距时最优选择发生切换。上述等号模型只说明抽象矩形定理的边界。

## 穿过半距

正余量表示该项可能进入稀疏区间。

      g    L   zero    cost   min t    margin
     58   21     20    1810     905      -256
     58   22     21    1780     890      -196
     58   23     22    1754     877      -144
     58   24     23    1732     866      -100
     58   25     24    1714     857       -64
     58   26     25    1700     850       -36
     58   27     26    1690     845       -16
     58   28     27    1684     842        -4
     58   29      0    1682     841         0
     58   30      0    1626     813       112
     58   31      0    1570     785       224
     58   32      0    1514     757       336
     58   33      0    1458     729       448
     58   34      0    1402     701       560
     58   35      0    1346     673       672
     58   36      0    1290     645       784
     58   37      0    1234     617       896
     58   56      0     170      85      3024
     58   57      0     114      57      3136
     58   58      0      58      29      3248
     58   59      0      59      30      3244

## 穿过半距

正余量表示该项可能进入稀疏区间。

      g    L   zero    cost   min t    margin
     46   15     14    1186     593      -256
     46   16     15    1156     578      -196
     46   17     16    1130     565      -144
     46   18     17    1108     554      -100
     46   19     18    1090     545       -64
     46   20     19    1076     538       -36
     46   21     20    1066     533       -16
     46   22     21    1060     530        -4
     46   23      0    1058     529         0
     46   24      0    1014     507        88
     46   25      0     970     485       176
     46   26      0     926     463       264
     46   27      0     882     441       352
     46   28      0     838     419       440
     46   29      0     794     397       528
     46   30      0     750     375       616
     46   31      0     706     353       704
     46   44      0     134      67      1848
     46   45      0      90      45      1936
     46   46      0      46      23      2024
     46   47      0      47      24      2020

## 穿过半距

正余量表示该项可能进入稀疏区间。

      g    L   zero    cost   min t    margin
     30    7      6     578     289      -256
     30    8      7     548     274      -196
     30    9      8     522     261      -144
     30   10      9     500     250      -100
     30   11     10     482     241       -64
     30   12     11     468     234       -36
     30   13     12     458     229       -16
     30   14     13     452     226        -4
     30   15      0     450     225         0
     30   16      0     422     211        56
     30   17      0     394     197       112
     30   18      0     366     183       168
     30   19      0     338     169       224
     30   20      0     310     155       280
     30   21      0     282     141       336
     30   22      0     254     127       392
     30   23      0     226     113       448
     30   28      0      86      43       728
     30   29      0      58      29       784
     30   30      0      30      15       840
     30   31      0      31      16       836

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P692.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S692
    def kBudget (g L a t : Nat) := a < L  /\  L + a*L+(g-1-a)*(g-L) <= 2*t
    theorem heavy (g L a t : Nat) (g0 : 2 <= g) (sa : a < g)
        (p : kBudget g L a t) (thin : 4*t < g*g) :
        g < 2*L  /\  g*(g-1) <= 2*t+(g-2)*L := by
      obtain <q,r> := p
      have e : g*(g-1) + g = g*g := by
        rw [<- Nat.mul_succ]; congr 1; omega
      have u : (g-2)*L+2*L=g*L := by rw [<- Nat.add_mul]; congr 1; omega
      by_cases h : 2*L <= g
      * have b := Nat.mul_le_mul_right (g-2*L) (show g-L <= g-1-a by omega)
        have z := congrArg (fun n : Nat => n*L) (show g=(a+1)+(g-1-a) by omega)
        simp only [Nat.add_mul,Nat.one_mul] at z
        rw [show g-L=L+(g-2*L) by omega, Nat.mul_add] at r
        have w := Nat.mul_le_mul_right (g-2*L) (show g <= 2*(g-L) by omega)
        rw [Nat.mul_sub, Nat.mul_left_comm g 2 L, Nat.mul_assoc] at w
        have y := Nat.mul_le_mul_left g h
        rw [Nat.mul_left_comm] at y
        omega
      * refine <by omega, ?_>
        have b := Nat.mul_le_mul_left a (show g-L <= L by omega)
        have v := congrArg (fun n : Nat => n*(g-L)) (show g-1=a+(g-1-a) by omega)
        simp only [Nat.add_mul] at v
        have w := Nat.mul_le_mul_left (g-1) (show g <= L+(g-L) by omega)
        rw [Nat.mul_add,Nat.mul_comm _ g] at w
        have y : (g-1)*L+L=g*L := by
          rw [<- Nat.succ_mul]; congr 1; omega
        omega
    #print axioms heavy
    end S692

