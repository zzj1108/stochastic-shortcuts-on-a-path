# A twelve-unit premium on exterior directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At doubled odd count at most 2412, every direction leaving the common cover needs twelve odd partners above the base unit at its inside endpoint.

## II   Covering both graphs

Take W of Study 761. At x inside W let d count directions and g those remaining inside. Each external endpoint y has direction degree at most ten and k(y) at most its direction degree plus 54.

In the angle at y the point x has odd degree. Study 760 supplies at least twelve zero-row positions joined to x. As twelve is even this group needs at least thirteen. Charge one for each internal direction to get

    k(x) >= g+13(d-g) = d+12(d-g)

## Internal density below truncation

Let Y consist of points in W with k at most d plus 54. Then d is at least twelve and d minus g at most four. Every member has at least eight direction neighbours inside W. Four external directions require k at least d plus 48.

## Scope of verification

Lean checks the mixed-group price and resulting minimum internal direction count.

Enumerate internal and external splits, recording the least internal degree compatible with the unsaturated regime.

## Splitting directions at a given degree

Enumerate internal and external splits, recording the least internal degree compatible with the unsaturated regime.

       d   min inside   max outside    min k at max
      12            8             4              60
      14           10             4              62
      16           12             4              64
      18           14             4              66
      20           16             4              68
      22           18             4              70
      24           20             4              72
      26           22             4              74
      28           24             4              76
      30           26             4              78
      32           28             4              80
      34           30             4              82
      36           32             4              84
      38           34             4              86
      40           36             4              88
      42           38             4              90
      44           40             4              92
      46           42             4              94
      48           44             4              96
      50           46             4              98
      52           48             4             100
      54           50             4             102
      56           52             4             104

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P764.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S764
    theorem charge (k d g A B : Nat) (p : g <= d) (i : g <= A)
        (e : 13*(d-g) <= B) (h : A+B <= k) :
        d+12*(d-g) <= k  /\  (k <= d+54  ->  d <= g+4)  /\ 
        (k <= d+54  ->  12 <= d  ->  8 <= g) := by omega
    #print axioms charge
    end S764

