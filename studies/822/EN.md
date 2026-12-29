# Two root budgets and an unused neighborhood term

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Summing the joint row charge over 57 neighbors yields a root inequality alongside Study 756. A nonnegative neighborhood term tracks equality.

## III   Symmetric directions and projections

Let R be the sum of H degrees, twice B, and T the sum of direction degrees. T has this meaning throughout this part. Write K for k plus d at the root and z for its number of neighbors with zero V rows. In Study 821 the terms c and t use two steps and b uses one.

    sum (c+t+b) = R+T+56K-(A d)(x)

This follows from the integer identity A squared plus A equals 56 times identity plus the all-ones matrix. Only the two-step sum occurs for the direction degrees, giving the negative last term.

## Simultaneous restrictions

Drop that term and apply Study 821. Include Study 756 with the very same z.

    R+T+56K >= 2Kz+(57-z) min(114,58+2k)
    R+56k >= (2k+d)z+(57-z) min(112,58+k-d)

The second often dominates at small d. The first constrains larger k inaccessible to the direction budget alone. Both are necessary and summing them requires paying R twice.

## Scope of verification

Lean derives the combined budget from class charges and the two-step identity.

Use deterministic nonnegative vertex weights on degree-three and degree-seven models and check the full sum including the discarded term.

## Two summation orders in smaller models

Use deterministic nonnegative vertex weights on degree-three and degree-seven models and check the full sum including the discarded term.

     degree   roots     total k   total d     removed
          3      10          45        20          60
          3      10          65        30          90
          3      10          72        34         102
          3      10          66        31          93
          3      10          60        28          84
          7      50         289       133         931
          7      50         311       144        1008
          7      50         307       142         994
          7      50         303       140         980
          7      50         299       138         966

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P822.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S822
    theorem joint (a b c r t k d z m j : Nat)
        (p : a+b+c+j=r+t+56*(k+d)) (u : z <= 57)
        (e : 2*(k+d)*z <= a) (f : (57-z)*m <= b+c) :
        2*(k+d)*z+(57-z)*m+j <= r+t+56*(k+d)  /\ 
        2*(k+d)*z+(57-z)*m <= r+t+56*(k+d) := by
      have w : z <= 57  /\  2*(k+d)*z+(57-z)*m+j <= r+t+56*(k+d) := <u,by omega>
      omega
    #print axioms joint
    end S822

