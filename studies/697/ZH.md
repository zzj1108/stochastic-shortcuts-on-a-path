# 外部中心占用与高列重分支的副本下界

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

假设奇表图 H 非空且方向矩阵为零。若所有活动列重量至少58，则彼得森副本数 P 加奇修正数 m 至少116。我们进一步处理支撑恰有115点且仅一列轻的情形。关键是把支撑外的共同邻点计入副本成本。

## 1　外部二次接触不能承载奇表

设 H 有 B 条边，活动集 U 大小 u。原图中每点 v 有 q(v) 个 U 邻点。把每条 H 边交给其唯一共同邻点，令 h 为交给 U 外的总量。零方向使 H 在任何邻域内的诱导图度数全偶，所以 q 等于二的中心不接收任何边。

外点不能恰有一个 U 邻点，否则 AH 在该行等于 H 的一个非零行，违背第656篇的支撑。故外点接收量至多 q 乘 q 减二的积。对 q 至少三，这一数已经不小于全部无序对数。

## 2　扣除外部的一阶关联

令 I 和 O 分别为内外点上 q 乘 q 减一的积之和，Q 为外点 q 的和。每对不同 U 点若相邻则没有共同邻点，否则恰有一个。总关联为57u。因此

    I+O+58u = u^2+Q       2(B-h) <= I       h+Q <= O
    2B+58u <= u^2+h

末项 h 必须保留。三次接触可以承载三条边，此时扣掉一阶关联后只够支付一次无序计数。

## 3　副本在中心的额外费用

活动点中至多 m 点接触奇修正，因为奇修正图度数全偶且有 m 条边。其余点的 H 列等于副本奇偶列。列重至少58时至少需要十份副本关联。每张外部中心表除至多 m 张外都含副本，副本也必含其共同中心，在该中心至多给出三对。

    30(P+m)+m >= 30u+h      h >= 116u-u^2

外部中心与内部端点两笔关联不交。第648、656篇给出 u 至少102。若 P 加 m 至多115，则 u 至多118，且当 u 至少116时直接用内部十次计价已经矛盾。对于102至115，B 至少为29u 又至多为30P 加 m，故 m 至多16，外部补项排除所有剩余值。

## 4　仅一列轻的临界形状

当 u 为115且有一个二重列，另114列至少58，总度至少6614，故 h 至少59。二重列若未接触奇修正，按第650篇至少有四次副本关联。于是

    3432+h <= 30(P+m)+m      3307 <= B <= 30P+m

若 P 加 m 至多115，后式推出 m 至多四，前式矛盾。Lean 核验中心局部预算、消元和两种端点情形。图上分配及交集性质由正文与所引前篇给出。

## 外部中心的容量

二次接触不允许方向边，三次接触可以恰好用满容量。

       q   max h      cost   slack
       0       0         0       0
       2       0         0       0
       3       3         3       0
       4       6         8       2
       5      10        15       5
       6      15        24       9
       7      21        35      14
       8      28        48      20
       9      36        63      27
      10      45        80      35
      11      55        99      44
      12      66       120      54
      13      78       143      65
      14      91       168      77
      15     105       195      90
      16     120       224     104
      17     136       255     119
      57    1596      3135    1539

## 重列分支的末端余量

反设副本加奇修正不超过115，先由表数上限约束 m，再计算额外费用。

       u   min B    min h    max m      slack
     102    2958     1428       16       1022
     103    2987     1339       15        964
     104    3016     1248       14        904
     105    3045     1155       13        842
     106    3074     1060       12        778
     107    3103      963       11        712
     108    3132      864       10        644
     109    3161      763        9        574
     110    3190      660        8        502
     111    3219      555        7        428
     112    3248      448        6        352
     113    3277      339        5        274
     114    3306      228        4        194
     115    3335      115        3        112

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P697.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S697
    theorem external (q h : Nat) (two : 2*h+q <= q*q)
        (small : q <= 2  ->  h=0) (touch : q != 1) :
        h+2*q <= q*q := by
      by_cases b : q <= 2
      * have a := small b
        have c : q=0  \/  q=2 := by omega
        rcases c with c|c <;> subst q <;> omega
      * have x := Nat.mul_le_mul_left q (show 3 <= q by omega)
        rw [Nat.mul_comm q 3] at x
        omega
    theorem capacity (u B h i o q : Nat)
        (inside : 2*B <= i+2*h) (outside : h+q <= o)
        (pairs : i+o+58*u = u*u+q) :
        2*B+58*u <= u*u+h := by omega
    theorem scan : forall  u : Fin 116, 102 <= u.val  -> 
        u.val*u.val+3450+20 < 146*u.val := by decide +kernel
    theorem dense (u B h P m : Nat) (lo : 102 <= u) (inner : u <= P+m) (rows : B <=
         30*P+m)
        (deg : 58*u <= 2*B) (pos : 2*B+58*u <= u*u+h)
        (paid : 30*u+h <= 30*(P+m)+m) : 116 <= P+m := by
      by_cases b : u < 116
      * have a : u*u+3450+20 < 146*u := scan <u,b> lo
        omega
      * omega
    theorem oneLight (B h P m : Nat) (deg : 6614 <= 2*B)
        (pos : 2*B+58*115 <= 115*115+h)
        (paid : 3432+h <= 30*(P+m)+m)
        (rows : B <= 30*P+m) : 116 <= P+m := by omega
    #print axioms external
    #print axioms capacity
    #print axioms scan
    #print axioms dense
    #print axioms oneLight
    end S697

