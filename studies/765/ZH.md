# 有向接触的二阶矩及整数切线

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

对覆盖内任意子集，方向内部度的二阶阶乘矩至多为覆盖点的有序对数。整数切线在两个连续度数上同时取等。

## II　两张图的共同覆盖

设 W 大小 w，Y 是其子集，g(x) 为 x 在 W 内的方向度。对每个 x 取两个不同方向邻点，保留次序。无四圈保证不同的 x 不能给出同一有序对。

    sum_Y g(g-1) <= w(w-1)

若两点相邻，原图无三角形，这一对也不能出现。因此还可以扣掉 W 内的有向原图边数。

对任意非负整数 a，连续整数之间没有其他整数，故

    2ag <= g(g-1)+a(a+1)

其余量为 g 减 a 与 g 减 a 减一的积。保持这个整数修正，在后面选择十一和十五作为切点，分别处理两套费用。

## 核验范围

Lean 证明任意自然数切点的逐项不等式。

遍历0到57的度数，找出所有取等位置及相邻的最小严格余量。

## 两点定值的整数证书

遍历0到57的度数，找出所有取等位置及相邻的最小严格余量。

      tangent     equality     next slack
            1       [1, 2]            2
            2       [2, 3]            2
            3       [3, 4]            2
            4       [4, 5]            2
            5       [5, 6]            2
            6       [6, 7]            2
            7       [7, 8]            2
            8       [8, 9]            2
            9      [9, 10]            2
           10     [10, 11]            2
           11     [11, 12]            2
           12     [12, 13]            2
           13     [13, 14]            2
           14     [14, 15]            2
           15     [15, 16]            2
           16     [16, 17]            2
           17     [17, 18]            2
           18     [18, 19]            2
           19     [19, 20]            2
           20     [20, 21]            2
           21     [21, 22]            2
           22     [22, 23]            2
           23     [23, 24]            2
           24     [24, 25]            2

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P765.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S765
    theorem tangent (g a : Nat) : 2*a*g <= g*(g-1)+a*(a+1) := by
      have t : g <= g*g := by
        by_cases b : 0 < g
        * simpa using Nat.mul_le_mul_left g (show 1 <= g by omega)
        * simp [show g=0 by omega]
      by_cases h : g <= a
      * have b := Nat.mul_le_mul_left (a-g) (show g <= a+1 by omega)
        have e := Nat.mul_le_mul_right g h
        have f := Nat.mul_le_mul_right (a+1) h
        rw [Nat.sub_mul, Nat.sub_mul] at b
        simp only [Nat.sub_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm g 
        a,Nat.mul_assoc] at b e f |-
        omega
      * have b := Nat.mul_le_mul_left (g-a) (show a+1 <= g by omega)
        have e := Nat.mul_le_mul_right g (show a <= g by omega)
        have f := Nat.mul_le_mul_right (a+1) (show a <= g by omega)
        rw [Nat.sub_mul, Nat.sub_mul] at b
        simp only [Nat.sub_mul,Nat.mul_add,Nat.mul_sub,Nat.mul_one,Nat.mul_comm g 
        a,Nat.mul_assoc] at b e f |-
        omega
    #print axioms tangent
    end S765

