# Pricing symmetric directions in two regions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Split at direction degree six. Two linear local prices together with host mixing control the total direction degree.

## III   Symmetric directions and projections

Use the charge p equal to k plus dz with the notation of Study 822. Sum only over positive direction degrees. Study 763 identifies the sum of dz with the H degrees on zero V rows. These have direction degree zero, hence total price is at most R.

Take the high region of direction degree at least six, size w, and call the degree sums in the two regions h and l. The top nonprincipal host eigenvalue seven bounds directed edges inside by seven times w plus its square over 65. Every outgoing edge is also counted outside.

    T=h+l         65h <= 65l+455w+w^2

## Eliminating the unknown region size

Suppose low price reaches c times d and high price plus b times d reaches a, scaling the whole fee by a common factor. Use any price floor on the high region to cap w from R. Select a so that the second inequality below holds.

    scaled R + b h >= c l + a w       (b+c)(h-l) <= 2a w
    (c-b)T <= 2 scaled R

All three subsequent substitutions use this elimination. It also holds for an empty high region since no division by w is involved.

## Scope of verification

Lean proves the general integer elimination and mixing substitution. Replication conservation is in Study 763.

Compare spectral and maximum-degree bounds on directed internal edges.

## Internal degree cap in the high region

Compare spectral and maximum-degree bounds on directed internal edges.

        size     spectral     regular      saving
           1            7          57          50
           8           56         456         400
          16          115         912         797
          30          223        1710        1487
          50          388        2850        2462
          65          520        3705        3185
          80          658        4560        3902
          85          706        4845        4139
          92          774        5244        4470
         115         1008        6555        5547
         135         1225        7695        6470
         165         1573        9405        7832
         184         1808       10488        8680
         210         2148       11970        9822

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P823.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S823
    theorem eliminate (r a b c w h l : Nat) (p : b <= c)
        (x : c*l+a*w <= r+b*h) (y : (b+c)*h <= (b+c)*l+2*(a*w)) :
        (c-b)*(h+l) <= 2*r := by
      rw [Nat.sub_mul]
      have u := Nat.mul_le_mul_right (h+l) p
      simp only [Nat.add_mul,Nat.mul_add] at x y u |-
      omega
    theorem mixing (w h l cap : Nat) (a : w <= cap)
        (b : 65*h <= 65*l+455*w+w*w) :
        65*h <= 65*l+(455+cap)*w := by
      have t := Nat.mul_le_mul_right w a
      rw [Nat.add_mul]
      omega
    #print axioms eliminate
    #print axioms mixing
    end S823

