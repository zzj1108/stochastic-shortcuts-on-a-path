# Closed-neighbourhood costs for nonzero rows

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If z neighbours x and row z of V is nonzero, the combined odd-table charge at z is at least the minimum of 112 and 58 plus the degree gap at x.

## I   Transport parity and local cancellation

Use Study 752 and let v be the V weight at z. All weights are even since H and D have even rows. Write r for k(x) less d(x), the excess over directional parity. Let c(z) sum the H degrees at neighbours of z.

    c(z) >= t(z)+r       v <= k(z)+t(z)

For v from two to 56 the row of V times F adds v closed neighbourhoods modulo two. Study 711 bounds its weight below by v times the difference of 58 and v. Study 751 identifies it with the corresponding row of AH of weight at most c(z).

    c(z) >= v(58-v) >= 112

## A different source for large weights

For v at least 58 directly combine t and k. Retaining k(z) makes this work even for vertices incident with odd pairs.

    c(z)+k(z) >= min(112,58+r)

Truncation matters above gap 54. The first branch controls the image weight while the second controls the original row.

## Scope of verification

Lean checks the gap for small integer weights and unifies the two bounds.

For each root gap scan all admissible positive even weights and minimise the joint guarantee.

## Where truncation enters

For each root gap scan all admissible positive even weights and minimise the joint guarantee.

      gap    guarantee    test minimiser
        0           58               58
        4           62               58
        8           66               58
       12           70               58
       16           74               58
       20           78               58
       24           82               58
       28           86               58
       32           90               58
       36           94               58
       40           98               58
       44          102               58
       48          106               58
       52          110               58
       56          112                2
       60          112                2
       54          112                2
      110          112                2

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P754.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S754
    theorem interval : forall  i : Fin 57, 2 <= i.val  ->  112 <= i.val*(58-i.val) 
        := by decide +kernel
    theorem price (v c t k r : Nat) (p : 2 <= v) (even : v%2=0) (a : t+r <= c) (b :
         v <= k+t)
        (j : v <= 56  ->  v*(58-v) <= c) : min 112 (58+r) <= c+k := by
      by_cases h : v <= 56
      * have x : 112 <= v*(58-v) := interval <v,by omega> p
        have y := j h
        omega
      * omega
    #print axioms interval
    #print axioms price
    end S754

