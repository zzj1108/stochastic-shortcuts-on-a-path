# Column demand and total degree supply

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions the sum of k times the positive part of 58 minus k is bounded by the sum of k times internal host degree.

## III   Supports and weights with zero directions

Put M equal to AH. With directions zero, H equals M plus its transpose. M is therefore supported inside U times U. By Study 711 every M column weighs at least its demand, using zero beyond degree 58.

Count the same matrix by rows. At z in U it is the exclusive sum of H rows over host neighbours of z. Weight cannot exceed total input. Summing rows, the H degree of i is charged only at its q(i) internal host neighbours.

    sum_U k(58-k)_+ <= wt(M) <= sum_U kq

High internal degrees provide greater supply. Replacing every q by 57 would lose the critical constraint on small supports. The computation includes inputs failing the support test. When the last column is zero the restricted conclusion is unavailable.

## Scope of verification

Lean checks truncation and monotonicity of list summation.

For selected symmetric nonedge sets in small graphs compare projected demand with full and restricted supply.

## Checking exclusive support

For selected symmetric nonedge sets in small graphs compare projected demand with full and restricted supply.

     degree    edges   demand   full   restricted   inside
          3        1        6      6            0        0
          3        2       10     12            0        0
          3        3       12     18            0        0
          3        6       18     36           12        0
          3       10       21     60           38        0
          3       15       24     90           90        1
          3       20       18    120          120        1
          3       30        0    180          180        1
          7        1       14     14            0        0
          7        2       26     28            2        0
          7        3       36     42            2        0
          7        6       54     84            8        0
          7       10       70    140           16        0
          7       15      105    210           26        0
          7       20      140    280           36        0
          7      525        0   7350         7350        1
          7     1050        0  14700        14700        1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P724.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S724
    theorem clip (k r a : Nat) (h : k*r <= a+k*k) :
        k*(r-k) <= a := by
      rw [Nat.mul_sub]; omega
    theorem monotone (xs : List Nat) (f h : Nat  ->  Nat)
        (q : forall  x  in  xs, f x <= h x) :
        (xs.map f).sum <= (xs.map h).sum := by
      induction xs with
      | nil => simp
      | cons x t ih =>
        have a := q x (by simp)
        have b := ih (fun x h => q x (by simp [h]))
        simp only [List.map_cons,List.sum_cons]
        omega
    #print axioms clip
    #print axioms monotone
    end S724

