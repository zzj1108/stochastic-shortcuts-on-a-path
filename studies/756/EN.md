# A rooted degree identity and a full-row bound

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The odd degree, direction degree and number of zero-row neighbours at one root constrain the total odd count without first choosing a low-degree edge.

## I   Transport parity and local cancellation

Let k,d be the two degrees of x and z count zero V rows among its 57 host neighbours. Put R equal to twice the odd count B. Charge c(y) plus k(y) at each neighbour y. Adding host adjacency to its square counts every nonroot once and the root 57 times.

    A+A^2=56I+J        sum charges = R+56k

Use the two prices of Studies 754 and 755 to get

    R+56k >= z(2k+d)+(57-z) min(112,58+k-d)

## What can be discarded

Zero here means a row of V. Vanishing of AH alone pays twice k without guaranteeing the additional d. Treating every row as nonzero can also miss inexpensive zero rows.

The sum makes no assumption on exterior vertices. Later arguments use different limits on z across host edges and odd pairs.

## Scope of verification

Lean proves a list sum for any classification of 57 records and eliminates its total.

Use several nonuniform weights on two small graphs and recompute the identity at every root.

## Graph checks of the two-layer count

Use several nonuniform weights on two small graphs and recompute the identity at every root.

     degree   power    total       rooted sum     largest
          3       1       75              900          99
          3       2      232             2784         330
          3       3      293             3516         405
          3       4      277             3324         391
          3       5      378             4536         492
          3       6      268             3216         374
          3       7      266             3192         378
          7       1     1375            77000        1687
          7       2     1438            80528        1780
          7       3     1435            80360        1777
          7       4     1366            76496        1708
          7       5     1489            83384        1831
          7       6     1381            77336        1723
          7       7     1451            81256        1793

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P756.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S756
    def charge (a b : Nat) (p : Bool  x  Nat) : Prop :=
      (if p.1 then a else b) <= p.2
    theorem collect (a b : Nat) (L : List (Bool  x  Nat))
        (h : forall  p  in  L, charge a b p) :
        (L.filter Prod.fst).length*a+(L.filter (fun p => !p.1)).length*b <=
        (L.map Prod.snd).sum := by
      induction L with
      | nil => simp
      | cons p L ih =>
        have c := h p (by simp)
        have e := ih (fun t r => h t (by simp [r]))
        unfold charge at c
        cases t : p.1 <;> simp [List.filter_cons,t,Nat.add_mul] at c |- <;> omega
    theorem eliminate (R k S A B : Nat) (h : S=R+56*k)
        (a : A+B <= S) : A+B <= R+56*k := by omega
    #print axioms collect
    #print axioms eliminate
    end S756

