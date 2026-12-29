# 用同一顶点集覆盖异常非边并统一边比值

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

全偶时给每个顶点记录异常伙伴数及两种原图邻接数。我们证明它们定义的一个顶点集至少有600个成员。证明只在最后一步使用谱秩，因而可以更换局部门槛。

## 1　同时利用一对的两个方向

按第684篇，S 是异常端点集，E 为其补，r 为异常度，q 为到 S 的原图度。对二至56的整数 k，令 C 为好邻点数至多 k 的全部点，a 为到 C 的原图度。定义

    X={v : r(v)>k} union {v : q(v)+a(v) >= 57-k}

若异常对 uv 两端都不在 X，分别用两端作参考路起点。相加得

    q(u)+a(u)+r(u) + q(v)+a(v)+r(v) >= 114

但两组各至多56。故 X 覆盖每条异常非边。这里使用同一对的两条不等式，避免单独为 q 和 a 选择两个删点门槛。

## 2　在补集上比较原图边

X 包含 C，故每个保留点有超过 k 个好邻点。这些好邻点可以位于 X 内。任意保留边 vw 若 v 属于 S，第684篇使它进入 w 的比值等于 w 的局部值。若 v 是好点，定义已给同一结论。交换两端，对称情形两局部值相同，反对称情形均为零。

因此每个连通分量可使用一个公共比值。需要避免把不同分量的值直接等同。

## 3　较小分量合计至多十四点

反设 X 至多599点，余下至少2651点。由第671篇，两块之间无边时大小 a,b 满足

    3249ab <= 64(3250-a)(3250-b)

若每个分量至多1325点，逐个合并到首次达到663点，所得不超过1988点，另一侧至少663点，违反该式。故有分量大小 b 至少1326，令 a 为其余分量总大小。依次代入 b 的下界1326、2561、2634，推出 a 至多90、17、14。每一步使用 a 加 b 的下界更新下一次输入。

## 4　秩的矛盾

取大分量上的比值 h。在这里非边无偏差，边比值相同，对角为零。因此 Q 减 hG 的支撑由 X 与其余分量覆盖，最多613点。这违反第683篇的614下界。

Lean 核验两端合并、分量逐次收紧和覆盖算术。程序直接遍历各个小侧大小复算。局部比值在分量内的传播见第二节。

## 连通损失的直接扫描

固定删点数，枚举较小一侧并取混合估计允许的最大值。

       x   left   minor   cover     gap
     586   2664      14     600      14
     587   2663      14     601      13
     588   2662      14     602      12
     589   2661      14     603      11
     590   2660      14     604      10
     591   2659      14     605       9
     592   2658      14     606       8
     593   2657      14     607       7
     594   2656      14     608       6
     595   2655      14     609       5
     596   2654      14     610       4
     597   2653      14     611       3
     598   2652      14     612       2
     599   2651      14     613       1
     600   2650      14     614       0
     601   2649      14     615      -1
     602   2648      14     616      -2
     603   2647      14     617      -3
     604   2646      14     618      -4

## 两端同时保留的上限

两端的邻接和均低于阈值时检验双向不等式的矛盾。

       k     cut    pairs
       2      55     3025
       3      54     2916
       4      53     2809
       5      52     2704
       6      51     2601
       7      50     2500
       8      49     2401
       9      48     2304
      10      47     2209
      11      46     2116
      12      45     2025
      13      44     1936
      14      43     1849
      15      42     1764
      16      41     1681
      17      40     1600

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P685.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S685
    theorem combined (u v a b x y : Nat)
        (l : 57 <= v+x+a) (r : 57 <= u+y+b) :
        57 <= u+x+a  \/  57 <= v+y+b := by omega
    def separated (a b : Nat) : Prop :=
      3249*a*b <= 64*(3250-a)*(3250-b)
    theorem cap (a b m n : Nat) (h : separated a b)
        (x : m <= a) (y : n <= b)
        (z : 64*(3250-m)*(3250-n) < 3249*m*n) : False := by
      have p := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 x) y
      have q := Nat.mul_le_mul
        (show 64*(3250-a) <= 64*(3250-m) by omega)
        (show 3250-b <= 3250-n by omega)
      unfold separated at h
      omega
    theorem partition (a b : Nat) (h : separated a b)
        (x : 663 <= a) (y : a <= 1988) (s : 2651 <= a+b) : False :=
      cap a b 663 663 h x (by omega) (by decide)
    theorem giant (a b : Nat) (h : separated a b)
        (s : 2651 <= a+b) (p : 1326 <= b) : a <= 14 := by
      have t1 : a <= 90 := Nat.le_of_not_gt fun x =>
        cap a b 91 1326 h x p (by decide)
      have t2 : a <= 17 := Nat.le_of_not_gt fun x =>
        cap a b 18 2561 h x (by omega) (by decide)
      exact Nat.le_of_not_gt fun x =>
        cap a b 15 2634 h x (by omega) (by decide)
    theorem floorSize (w a c : Nat) (minor : a <= 14)
        (r : 614 <= c) (bound : c <= w+a) : 600 <= w := by omega
    #print axioms combined
    #print axioms cap
    #print axioms partition
    #print axioms giant
    #print axioms floorSize
    end S685

