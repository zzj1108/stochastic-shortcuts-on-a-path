# Centre exclusion for a complete bipartite twin cut

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If every active row has weight at least 58, neither a twin class nor its odd neighborhood can centre an odd edge between them. The triangle cut capacity gives a new charge.

## II   Overlaps and odd corrections

Take a class T of t twins from Study 816 and their common H neighborhood Y of size k. The sets are disjoint and every one of the tk pairs is an H edge, so no host edge joins them. Their centres must lie outside both sets.

Let m count odd corrections and P count copies. Study 801 leaves at most m correction endpoints. Every other active vertex needs at least 58 partners supplied by copies, six per incidence, hence ten incidences. Reserve at least ten times t plus k less m on these two sets.

## Two slots on the cut

Every crossing pair unpaid by odd corrections belongs to a copy containing its centre. Among the three neighbors in the copy the product of their counts on opposite sides is at most two, even if one lies elsewhere. Let J count copy incidences outside both sets. Then

    tk <= 2J+m        J+10(t+k) <= 10(P+m)
    78t+1160 <= 20(P+m)+m

The last line uses only k at least 58. Allowing all three pairs to cross would unnecessarily weaken the bound.

## Scope of verification

Lean proves the triangle cut capacity and deduces the twin cap from centre incidences.

Partition the three neighbors of a copy centre between the two sides and the remaining region.

## Cut capacity of a triangle

Partition the three neighbors of a copy centre between the two sides and the remaining region.

      class    partners    rest    cross
          0           0       3        0
          0           1       2        0
          0           2       1        0
          0           3       0        0
          1           0       2        0
          1           1       1        1
          1           2       0        2
          2           0       1        0
          2           1       0        2
          3           0       0        0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P817.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S817
    theorem triangle : forall  i j : Fin 4, i.val+j.val <= 3  -> 
        i.val*j.val <= 2 := by decide +kernel
    theorem cap (t k P m J : Nat) (a : 58 <= k) (b : t*k <= 2*J+m)
        (c : J+10*(t+k) <= 10*(P+m)) : 78*t+1160 <= 20*(P+m)+m := by
      have h := Nat.mul_le_mul_left t a
      rw [Nat.mul_comm t 58] at h
      omega
    #print axioms triangle
    #print axioms cap
    end S817

