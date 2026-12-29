# Root-degree gaps on either side of truncation

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At most 1206 odd tables force a dichotomy at small direction degree. Either odd degree is large or many neighbours have zero rows. The uniform floor above truncation is 72.

## I   Transport parity and local cancellation

Suppose R is at most 2412. Let k,d,z denote odd degree, direction degree and number of zero-row neighbours. If k exceeds d plus 54 then parity gives k at least 56. Both prices of Study 756 are at least 112.

    6384 <= R+56k       k>=72

If k is at most d plus 54 no truncation occurs. Expand both charges while retaining the coefficient of z and move terms with a negative sign.

    3306+k+z(k+2d) <= R+57d+58z

## Why zero rows are needed

At d at most ten the first two terms on the right total at most 2982. Thus z is positive and k plus twice d is below 58. For higher d this inference fails and we will instead charge direction neighbours.

## Scope of verification

Lean checks even rounding above truncation and exact rearrangement below it.

Enumerate the original bound and report last low degree, first high degree and least low-range zero count.

## Endpoints by direction degree

Enumerate the original bound and report last low degree, first high degree and least low-range zero count.

       d   last low     first high      min zero
       0         40             72            16
       2         38             72            16
       4         36             72            15
       6         34             72            14
       8         32             72            14
      10         30             72            12
      12         28             72            11
      14         26             72             7
      16         24             72             0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P757.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S757
    theorem large (R k z : Nat) (r : R <= 2412) (a : z <= 57)
        (p : k%2=0) (q : 112*z+112*(57-z) <= R+56*k) : 72 <= k := by omega
    theorem normal (R k d z : Nat) (p : d <= k) (a : z <= 57)
        (q : z*(2*k+d)+(57-z)*(58+k-d) <= R+56*k) :
        3306+k+z*(k+2*d) <= R+57*d+58*z := by
      have h : z*(58+k-d) <= 57*(58+k-d) := Nat.mul_le_mul_right _ a
      have h' : z*d <= z*(58+k) := Nat.mul_le_mul_left _ (by omega)
      rw [Nat.sub_mul] at q
      simp only [Nat.mul_sub,Nat.mul_add,Nat.mul_left_comm z 2] at q h h' |-
      omega
    #print axioms large
    #print axioms normal
    end S757

