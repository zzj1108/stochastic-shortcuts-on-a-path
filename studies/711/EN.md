# Closed-neighbourhood parity and exterior two-step slack

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a diameter-two Moore graph of degree r the symmetric difference of t closed neighbourhoods has size at least t times r plus one minus t. Even the exterior odd neighbours alone satisfy the bound.

## II   Adaptive covers of odd tables

Take a t-set Y. Write m(v) for degree into Y, i for the internal degree sum and a for the internal sum of m times its predecessor. Let p and q be the two corresponding exterior moments. Unique centres give

    p = rt-i       q = t(t-1)-i-a

The exterior odd count is at least p minus q, namely the claimed product plus a. Closing neighbourhoods changes parity only inside Y and cannot erase these exterior contributions. Subtracting t from a whole-graph open-neighbourhood estimate would waste t.

## When the floor is attained

Equality outside requires internal degrees at most one and exterior contacts at most two. Equality also for the closed sum forces internal degrees exactly one, so Y induces a perfect matching. Conversely the matching and exterior conditions suffice.

In degree 57 a positive even t at most 56 gives at least 112. This separates low-cost exterior readings from large direction sets.

## Scope of verification

Lean checks the odd-indicator estimate and elimination of interior and exterior moments.

Enumerate all subsets in degree three and subsets through size four in degree seven.

## Small-graph minima and equalities

Enumerate all subsets in degree three and subsets through size four in degree seven.

     degree   t   tested   outside min   closed min   floor
          3   0        1             0            0       0
          3   1       10             3            4       3
          3   2       45             4            4       4
          3   3      120             3            4       3
          3   4      210             0            0       0
          3   5      252             1            4      -5
          3   6      210             0            0     -12
          3   7      120             1            4     -21
          3   8       45             0            4     -32
          3   9       10             1            4     -45
          3  10        1             0            0     -60
          7   0        1             0            0       0
          7   1       50             7            8       7
          7   2     1225            12           12      12
          7   3    19600            15           16      15
          7   4   230300            16           16      16

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P711.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S711
    theorem indicator (m : Nat) : m <= m%2+m*(m-1) := by
      by_cases a : m <= 1
      * omega
      have b := Nat.mul_le_mul_left m (show 1 <= m-1 by omega)
      rw [Nat.mul_one] at b
      omega
    theorem outside (r t i a p q h : Nat) (x : p+i=r*t)
        (y : q+i+a+t=t*t) (z : p <= h+q) :
        r*t+t+a <= h+t*t := by omega
    theorem rangeBound : forall  t : Fin 57, 2 <= t.val  -> 
        112 <= t.val*(58-t.val) := by decide +kernel
    #print axioms indicator
    #print axioms outside
    #print axioms rangeBound
    end S711

