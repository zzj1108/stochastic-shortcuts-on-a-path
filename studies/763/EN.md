# A global identity for zero-row replication

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For symmetric directions the sum of replication counts equals total odd degree at zero V rows. Any set of direction-active points may therefore charge both its own degrees and replication.

## II   Covering both graphs

Let Z index zero V rows and C consist of direction-active vertices. They are disjoint by Study 753. Each host neighbourhood at x contains z(x) members of Z receiving d(x) odd partners there.

    sum_x d(x)z(x) = sum_{a in Z} k(a) <= B

Each odd pair touching Z has one endpoint there and the other in C with a unique centre. Thus the right side is at most the number of odd pairs. For any subset Y of C the doubled count pays both charges.

    sum_Y (k+dz) <= 2B

This need not extend to covers meeting Z. We will separate vertices beyond truncation from the remaining direction-active vertices.

## Scope of verification

Lean checks the disjoint-charge rule on arbitrary lists.

On two models take disjoint candidate zero rows and direction vertices, build all replicated pairs and recount the total.

## Counting by centres

On two models take disjoint candidate zero rows and direction vertices, build all replicated pairs and recount the total.

      degree    candidates    replicated   incidence sum
           3             1             2               2
           3             3             6               6
           3             5            10              10
           7             1             0               0
           7             7             0               0
           7            13             0               0
           7            19             0               0
           7            25            10              10
           7            31            22              22
           7            37            34              34
           7            43            46              46

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P763.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S763
    theorem sumBound (L : List (Nat  x  Nat)) (R a b : Nat)
        (p : (L.map Prod.fst).sum <= a)
        (q : (L.map Prod.snd).sum <= b) (h : a+b <= R) :
        (L.map (fun x => x.1+x.2)).sum <= R := by
      have eq : (L.map (fun x => x.1+x.2)).sum =
          (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
        clear p q
        induction L with
        | nil => rfl
        | cons t ts ih => simp only [List.map_cons,List.sum_cons]; omega
      omega
    #print axioms sumBound
    end S763

