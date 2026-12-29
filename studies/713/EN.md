# An extra cost for each nonzero exterior hit

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For an active root x of odd-table degree k at most 28, any exterior neighbour z with nonzero AH row has neighbour degree sum at least 58 plus k minus the root direction degree.

## II   Adaptive covers of odd tables

Use Study 712 and write c for the sum of H degrees over neighbours of z, t for the sum of direction degrees. Input weight bounds the exclusive sum. The difference of the two degrees is nonnegative at each neighbour and x contributes k minus d.

    c >= wt((AH)_z)       c >= t+k-d

A nonzero row requires positive even t. Through 56, Study 711 gives c at least 112, above the largest target 86. From 58 onwards the second bound suffices. Each hit thus recovers the root degree difference beyond the ordinary distance 58.

## Effect on sparsity tests

For k equal to 28 and d four, eighteen nonzero exterior hits add 432 degree units. Columns other than x are disjoint across hits. The repeated root degree must be subtracted hit by hit when summing. The next study makes that charge explicit.

## Scope of verification

Lean derives the threshold from the closed bound and the root deficit.

Fix root degree 28 and direction degree zero, fourteen or 28, testing even endpoint sizes.

## Transition in direction size

Fix root degree 28 and direction degree zero, fourteen or 28, testing even endpoint sizes.

     t     closed floor   d0 cost    d14 cost    d28 cost
     2              112         112           -           -
     4              216         216           -           -
     6              312         312           -           -
     8              400         400           -           -
    10              480         480           -           -
    12              552         552           -           -
    14              616         616         616           -
    16              672         672         672           -
    18              720         720         720           -
    20              760         760         760           -
    22              792         792         792           -
    24              816         816         816           -
    26              832         832         832           -
    28              840         840         840         840
    30              840         840         840         840
    32              832         832         832         832
    34              816         816         816         816
    36              792         792         792         792
    38              760         760         760         760
    40              720         720         720         720
    42              672         672         672         672
    44              616         616         616         616
    46              552         552         552         552
    48              480         480         480         480
    50              400         400         400         400
    52              312         312         312         312
    54              216         216         216         216
    56              112         112         112         112
    58                0          86          72          58
    60                0          88          74          60
    62                0          90          76          62
    64                0          92          78          64

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P713.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S713
    theorem exterior (k d t c : Nat) (a : k <= 28)
        (p : 2 <= t) (q : t%2=0) (r : t+k <= c+d)
        (s : t*(58-t) <= c) : 58+k <= c+d := by
      by_cases b : t <= 56
      * have w : 112 <= t*(58-t) := by
          have m := Nat.mul_le_mul_right (t-2) b
          have l : (58-t)*t+t*t=58*t := by rw [<- Nat.add_mul]; congr 1; omega
          have e : t*(t-2)+t*2=t*t := by rw [<- Nat.mul_add]; congr 1; omega
          have f : 56*(t-2)+56*2=56*t := by rw [<- Nat.mul_add]; congr 1; omega
          rw [Nat.mul_comm (58-t)] at l
          omega
        omega
      * omega
    #print axioms exterior
    end S713

