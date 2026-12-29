# Three linear bounds from the local feasible region

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Under an odd degree sum at most 2588 we certify three pointwise prices. Direction degrees two and four always cost at least twelve times their value.

## III   Symmetric directions and projections

Invert Study 822 by Study 824 with R capped at 2588 and T successively capped at 2588, 739 and 539. The price p is k plus dz. Positive direction degrees are even from two to 56 with k at least d.

For d at most four, p reaches twelve times d throughout. For d at least six each row gives a T cap, a price floor and a sloping constraint.

    2588      p >= 14      10p+50d >= 840
     739      p >= 28      10p+24d >= 610
     539      p >= 32      10p+ 9d >= 540

## Why the grid suffices

For k at least 84 all three inequalities follow from p at least k. The remaining positive even k have 41 values. Select the relevant low or high constraint by d. Increasing the budget only weakens necessary prices, so each cap may replace the actual value.

## Scope of verification

Lean checks the linear floors on a finite grid. Study 824 verifies inversion. The program instead searches all zero counts directly.

Enumerate even k and zero counts in the two original tests of Study 822 under three budgets without additional cut assumptions.

## Minimum price by direction degree

Enumerate even k and zero counts in the two original tests of Study 822 under three budgets without additional cut assumptions.

       d      T2588    T739    T539    min k at last
       2         26      26      26                2
       4         48      48      48                4
       6         66      66      66                6
       8         68      68      68               68
      10         68      68      68               68
      12         48      48      68               68
      14         14      28      48               48
      16         16      32      46               46
      18         18      36      44               44
      20         20      38      42               42
      22         22      36      40               40
      24         24      34      38               38
      26         26      32      36               36
      28         28      30      34               34
      30         30      30      32               32
      32         32      32      32               32
      34         34      34      34               34
      36         36      36      36               36
      38         38      38      38               38
      40         40      40      40               40
      42         42      42      42               42
      44         44      44      44               44
      46         46      46      46               46
      48         48      48      48               48
      50         50      50      50               50
      52         52      52      52               52
      54         54      54      54               54
      56         56      56      56               56

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P825.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S825
    def need (p q b : Nat) :=
      if 57*q <= b then 0 else if q <= p then 99 else (57*q-b-1)/(q-p)+1
    def floorZ (k d T : Nat) :=
      max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
          (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
    def price (k d T : Nat) := k+d*floorZ k d T
    def valid (k d : Nat) : Bool :=
      let x := price k d 2588
      let y := price k d 739
      let z := price k d 539
      decide (d <= k  -> 
        (d <= 4  ->  12*d <= x  /\  12*d <= y  /\  12*d <= z)  /\ 
        (6 <= d  ->  14 <= x  /\  840 <= 10*x+50*d  /\ 
          28 <= y  /\  610 <= 10*y+24*d  /\  32 <= z  /\  540 <= 10*z+9*d))
    theorem grid : forall  i : Fin 41, forall  j : Fin 28,
        valid (2*i.val+2) (2*j.val+2)=true := by decide +kernel
    #print axioms grid
    end S825

