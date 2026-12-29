# Exclusion of two small endpoints on a direction edge

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With symmetric directions and R at most 2588, each direction edge has an endpoint of combined degree at least 62. Two prices for exterior endpoints come from the same calculation.

## III   Symmetric directions and projections

Use K equal to k plus d as in Study 822. For positive direction degree and K below 62, both degrees are even between two and 60 with d at most k. Apply Study 824 to both tests with T capped at 466 by Study 826. Use the larger lower bound. Write f for rounding up to the next odd integer, including the input.

    z+d >= k+2        2z+d >= 24        2f(z)+d >= 26

All three left sides are monotone in z. A returned value of 99 certifies infeasibility, so no actual row is lost. The last two bounds need separate evaluation. At d and z both eight they are simultaneously tight.

## From endpoints to a cover

For adjacent small endpoints in D, Study 759 gives the following inequality and its reverse. Adding contradicts the first bound above. Thus vertices of positive direction degree and K at least 62 cover D. Vertices with zero direction degree are excluded here.

    z(x)+d(y) <= k(y)+1

## Scope of verification

Lean checks the entire inverted grid, rounding up to odd weight and the endpoint contradiction.

Minimize each column separately. The last three minima need not occur at the same row.

## Feasible points below combined degree 62

Minimize each column separately. The last three minima need not occur at the same row.

       d   number   z+d-k    2z+d    2f+d
       2       21       2      26      28
       4       19       5      26      26
       6       17       7      26      28
       8       15       8      24      26
      10       13       8      26      28
      12       11       9      30      30
      14        9      10      34      36
      16        8      11      38      38
      18        6      14      46      48
      20        4      17      54      54
      22        3      22      66      68
      24        1      30      84      86

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P827.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S827
    def need (p q b : Nat) :=
      if 57*q <= b then 0 else if q <= p then 99 else (57*q-b-1)/(q-p)+1
    def floorZ (k d T : Nat) :=
      max (need (2*k+d) (min 112 (58+k-d)) (2588+56*k))
          (need (2*(k+d)) (min 114 (58+2*k)) (2588+T+56*(k+d)))
    def f (z : Nat) := z+1-z%2
    theorem costs : forall  i j : Fin 30,
        let k := 2*i.val+2
        let d := 2*j.val+2
        let z := floorZ k d 466
        d <= k  ->  k+d < 62  ->  k+2 <= z+d  /\  24 <= 2*z+d  /\  26 <= 2*f z+d :=
         by
      decide +kernel
    theorem mono (x y : Nat) (p : x <= y) : f x <= f y := by unfold f; omega
    theorem cover (k d z a b r : Nat) (x : k+2 <= z+d) (y : a+2 <= r+b)
        (p : z+b <= a+1) (q : r+d <= k+1) : False := by omega
    #print axioms costs
    #print axioms mono
    #print axioms cover
    end S827

