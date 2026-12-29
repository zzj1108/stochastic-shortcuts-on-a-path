# Charging peeled edges in their actual order

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Splitting witnesses between the initial set and earlier deletions gives a mixing bound counting internal edges just once.

## V   Corrections and Petersen counts

In the degree 57 host remove S first, then repeatedly peel remaining degree below k. Let X be the first x later deletions. Write e for edges to S and f for unordered edges within X. Each step has at least 58 minus k previously removed neighbours.

    e+f >= (58-k)x

An internal edge witnesses only the later endpoint. Using the final union as in Study 690 counts it twice. The difference is exactly f independently of the chosen order.

## Choosing the vector

Let M be twice adjacency plus the identity. In pairing X with a weighted vector, matching the coefficients of both kinds of edges forces twice as much weight on S as on X. Normalisation gives

    Y=2 1_S + 1_X       <1_X,MY> = 4(e+f)+x >= (233-4k)x

The identity contributes X itself. The weight ratio is unique only for this two-weight choice with equal coefficients.

## Scope of verification

Lean proves prefix accounting for arbitrary records and checks the shifted coefficients.

For every sampled order compare successive payments to induced edge counts at every prefix.

## Order checks on small models

For every sampled order compare successive payments to induced edge counts at every prefix.

      degree    seed    steps    ordered    double    surplus
           3       1        9         15        27        12
           3       3        7         15        21         6
           3       5        5         13        15         2
           3       7        3          9         9         0
           3       9        1          3         3         0
           7       1       49        175       343       168
           7      10       40        165       280       115
           7      19       31        157       217        60
           7      28       22        134       154        20
           7      37       13         80        91        11
           7      46        4         25        28         3

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P741.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S741
    def admissible (r : Nat) (L : List (Nat  x  Nat)) :=
      forall  t  in  L, r <= t.1+t.2
    theorem price (r : Nat) (L : List (Nat  x  Nat)) (h : admissible r L) :
        r*L.length <= (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
      induction L with
      | nil => simp
      | cons a L ih =>
        have b := h a (by simp)
        have c := ih (fun t ht => h t (by simp [ht]))
        simp only 
        [List.length_cons,List.map_cons,List.sum_cons,Nat.mul_add,Nat.mul_one]
        omega
    theorem weight (a b : Nat) (h : 2*a=4*b) : a=2*b := by omega
    #print axioms price
    #print axioms weight
    end S741

