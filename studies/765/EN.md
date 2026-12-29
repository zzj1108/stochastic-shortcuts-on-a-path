# The second moment of directed contacts and integer tangents

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

On any subset of a cover, the factorial second moment of internal direction degrees is at most its ordered pair count. An integer tangent is tight at two consecutive degrees.

## II   Covering both graphs

Let W have size w and Y be any subset. Write g(x) for the number of directions into W. At each x choose two distinct direction neighbours in order. The absence of quadrangles precludes another x with the same ordered pair.

    sum_Y g(g-1) <= w(w-1)

Adjacent pairs cannot occur either since the host has no triangles. The bound can therefore be reduced by the host arcs within W.

For any nonnegative integer a the absence of integers strictly between consecutive integers gives

    2ag <= g(g-1)+a(a+1)

The slack is the product of g minus a and g minus a minus one. We retain this integer correction at breakpoints eleven and fifteen for two different budgets.

## Scope of verification

Lean proves the pointwise bound for any natural breakpoint.

Scan degrees zero through 57 and locate all equality positions and the least positive slack.

## Two-point integer certificates

Scan degrees zero through 57 and locate all equality positions and the least positive slack.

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

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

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

