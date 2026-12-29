# Inverting a two-price inequality over integers

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Invert a root inequality into a lower bound on zero rows. This necessary test distinguishes the base price, a possible discount and outright impossibility.

## III   Symmetric directions and projections

For either inequality in Study 822 let p price zero rows, q be the floor for remaining neighbors and b the budget. Feasibility at z zero rows requires

    p z + q(57-z) <= b       0 <= z <= 57

If 57q fits, take lower bound zero. Even when p is more expensive the original budget remains necessary. If the budget is short and p is no cheaper, there is no solution and 99 marks overflow. Otherwise divide the deficit by the positive discount and round up.

    need = 1 + floor((57q-b-1)/(q-p))       when b<57q and p<q

Take the greater of the two floors. Above 57 there is an immediate obstruction even when the charges arise from different weight regimes. Passing this test does not establish realizability.

## Scope of verification

Lean proves inversion for arbitrary natural prices including truncated subtraction and zero denominator.

For both prices between 0 and 15 compare the minimum feasible zero count at all budget breakpoints.

## Inversion versus exhaustive search

For both prices between 0 and 15 compare the minimum feasible zero count at all budget breakpoints.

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

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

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

