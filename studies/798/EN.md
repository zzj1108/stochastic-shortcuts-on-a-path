# Unordered separated triples and cancellation

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Each correction decomposes into shared contributions from unordered triples. Both the absolute and odd support counts have even residual terms.

## V   Copy incidences and obstructions

Take an unordered independent triple without a common centre. As in revised Study 621, composing three neighborhood matchings around it leaves three designated fixed symbols out of 57. Changing the starting point conjugates the permutation, while reversal inverts it. Removing those fixed symbols preserves transposition count and sign.

Assign each triple an integer w equal to its transposition count less its even-permutation indicator. It contributes identically to all three nonedge tables and the sum at a table is its correction. Write A for the absolute sum over unordered triples counted once and F for the number of odd weights.

## Two kinds of cancellation

The sum of magnitudes less the magnitude of the sum is twice the smaller of the positive and negative masses. The odd count less the parity bit of the sum is twice the number of disjoint pairs formed from the odd terms, pairing as many as possible. Sum the two half-differences over tables as C and J.

    3A=sum abs(delta)+2C       3F=m+2J
    3A >= 2d-m+2C             A,F even

Nonzero even corrections contribute at least two and odd ones at least one. Study 660 gives even m, and A has the parity of F, proving the last assertion.

## Scope of verification

Lean proves nonnegative even losses for arbitrary integer lists and combines triple counting. The transport conjugacy is explained in the text.

Enumerate bounded local contribution lists, check both residuals and count lists with neither loss.

## Small correction lists

Enumerate bounded local contribution lists, check both residuals and count lists with neither loss.

      length       tested     max abs loss     max odd loss    exact
           0            1                0                0        1
           1            5                0                0        5
           2           25                2                2       14
           3          125                4                2       35
           4          625                6                4       84
           5         3125                6                4      197
           6        15625                8                6      454
           7        78125               10                6     1031

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P798.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S798
    def mass (L : List Int) := (L.map Int.natAbs).sum
    def oddCount (L : List Int) := (L.map (fun i => i.natAbs%2)).sum
    theorem losses (L : List Int) :
        L.sum.natAbs <= mass L  /\  mass L%2=L.sum.natAbs%2  /\ 
        L.sum.natAbs%2 <= oddCount L  /\  oddCount L%2=L.sum.natAbs%2 := by
      induction L with
      | nil => decide
      | cons a L ih =>
        simp only [mass,oddCount,List.map_cons,List.sum_cons] at ih |-
        omega
    theorem triple (A F C J D d m : Nat) (a : 3*A=D+2*C) (b : 3*F=m+2*J)
        (p : m%2=0) (q : A%2=F%2) (u : 2*d <= D+m) :
        2*d+2*C <= 3*A+m  /\  m+2*J=3*F  /\  F%2=0  /\  A%2=0 := by omega
    #print axioms losses
    #print axioms triple
    end S798

