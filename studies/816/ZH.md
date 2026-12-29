# 由外部二重接触强制大孪生类

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

方向全零时，奇表活动集外的二重接触给出最大孪生类大小的二阶下界。内部中心越多，强制相同的行越多。

## II　副本重叠与奇修正

令 H 记录偶运输数为奇的非边，B 为其边数，A 为宿主邻接。假设 B 正且 D 即 AH 在原图边上的二元读数为零。第656篇给 H 等于 AH 加 HA，故 AH 的非零行列均在 H 活动集 U 内。记 u 为其大小。

记 q 为到 U 的宿主度，Q 为内部 q 之和，I 为内部 q 乘其前驱之和。外部不能有 q 等于一的点。若 q 等于二，则由 AH 行为零可知两位邻点在 H 中行完全相同。以 t 为最大相同行类大小，f 为外部二重接触点数的两倍。

    u(t-1) >= f >= 115u-u^2+I-Q

第一项因每对孪生点只有至多一个中心。第二项在外部求和二倍指示量至少为 q 乘三减 q 的差。外部一阶和为57u 减 Q，二阶阶乘和为 u 乘前驱减 Q 再减 I。

若 h 张奇表以外点为中心，内部至少用掉二倍 B 减 h 的差个有序对。该项不与外部二重接触重计。

## 核验范围

Lean 验证接触次数不等式和两次总量消元。孪生行识别沿用第648篇。

按邻接数检验二重接触指示量的二次下界，并记录多余部分。

## 外部接触的逐点松弛

按邻接数检验二重接触指示量的二次下界，并记录多余部分。

      contacts     indicator     lower      gap
             0             0         0        0
             2             2         2        0
             3             0         0        0
             4             0        -4        4
             5             0       -10       10
             6             0       -18       18
             7             0       -28       28
             8             0       -40       40
             9             0       -54       54
            10             0       -70       70
            11             0       -88       88
            12             0      -108      108
            13             0      -130      130
            14             0      -154      154

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P816.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S816
    theorem contact (q : Nat) (h : q != 1) :
        2*q <= q*(q-1)+(if q=2 then 2 else 0) := by
      by_cases c : q <= 2
      * have a : q=0  \/  q=2 := by omega
        rcases a with a|a <;> subst q <;> decide
      * have a := Nat.mul_le_mul_left q (show 2 <= q-1 by omega)
        rw [Nat.mul_comm q 2] at a
        omega
    theorem twins (u t f I Q E G : Nat)
        (a : Q+E=57*u) (b : G+Q+I+u=u*u)
        (c : 2*E <= G+f) (d : f+u <= u*t) :
        115*u+I <= f+u*u+Q  /\  116*u+I <= u*t+u*u+Q := by omega
    #print axioms contact
    #print axioms twins
    end S816

