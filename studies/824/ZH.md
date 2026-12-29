# 两价不等式的整数反演

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

将根的不等式变成零行数的下界。反演仅保留必要条件，明确区分原价、折扣和不可能情形。

## III　对称方向的总度与投影

在第822篇两式中，记每个零行的费用为 p，每个其余邻点的最低价为 q，预算为 b。若 z 个零行可行，则

    p z + q(57-z) <= b       0 <= z <= 57

若预算足付57q，下界取零，即使 p 更贵也不能借此放宽预算本身。若预算不足且 p 不低于 q，则无解，以99表示越界。余下情形把差额除以正的单价差并向上取整。

    need = 1 + floor((57q-b-1)/(q-p))       when b<57q and p<q

两个门槛取较大者。若该数超过57，即使两套单价分别来自不同的行重区间，也能立即排除。反过来，未越界不能证明能在同一个图上实现。

## 核验范围

Lean 对任意自然数证明带截断减法的反演，包含零分母分支。

对两种单价各取0至15，比较所有预算拐点处的最小可行零行数。

## 反演与逐点搜索

对两种单价各取0至15，比较所有预算拐点处的最小可行零行数。

      price p    budgets    impossible   mismatches
            0       2426             0            0
            1       2327            15            0
            2       2270            15            0
            3       2270            15            0
            4       2270            15            0
            5       2270            15            0
            6       2270            15            0
            7       2270            15            0
            8       2270            15            0
            9       2270            15            0
           10       2270            15            0
           11       2270            15            0
           12       2270            15            0
           13       2270            15            0
           14       2327            15            0
           15       2441            15            0

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

    P824.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S824
    def need (p q b : Nat) :=
      if 57*q <= b then 0 else if q <= p then 99 else (57*q-b-1)/(q-p)+1
    theorem invert (p q b z : Nat) (a : z <= 57)
        (h : p*z+q*(57-z) <= b) : need p q b <= z := by
      rw [Nat.mul_sub,Nat.mul_comm q 57] at h
      have u := Nat.mul_le_mul_left q a
      rw [Nat.mul_comm q 57] at u
      unfold need
      split
      * omega
      * split
        next f =>
          have e := Nat.mul_le_mul_right z f
          omega
        next f =>
          apply Nat.succ_le_of_lt
          apply (Nat.div_lt_iff_lt_mul (show 0 < q-p by omega)).2
          rw [Nat.mul_sub,Nat.mul_comm z q,Nat.mul_comm z p]
          omega
    #print axioms invert
    end S824

