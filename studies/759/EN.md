# Group costs and parity rounding on direction edges

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A direction edge provides more than a comparison of odd degrees. Charges from distinct directions add, with one extra entry for even zero counts.

## I   Transport parity and local cancellation

Place H edges within the host neighbourhood of x. The odd-degree vertices are precisely D(x). By Study 753 all z(x) zero-row neighbours have neighbourhood D(x). Thus for a direction neighbour y its H group centred at x contains at least z(x) partners and has odd size.

    f(z)=z+1-(z mod 2)         k(y) >= sum_{x in D(y)} f(z(x))

Groups for a fixed y are disjoint since the centre is unique. Unrecorded groups have even size, so the slack is even as well.

## Residual capacity of a single direction

Reserve one partner for every direction except x. The following bound results, with one more unit saved for even z(x).

    z(x) <= k(y)-d(y)+1

Unlike Study 758, xy here is a host edge. The injections are not interchangeable.

## Scope of verification

Lean checks rounding up to an odd integer and allocation over lists of directions.

Enumerate all angle graphs on six labels and find even vertices whose neighbourhood equals the odd set.

## Actual charges in small angles

Enumerate all angle graphs on six labels and find even vertices whose neighbourhood equals the odd set.

      copies   odd vertices     min odd degree    rounded
           0              2                  1          1
           0              4                  1          1
           0              6                  1          1
           1              2                  1          1
           1              4                  1          1
           2              2                  3          3
           2              4                  3          3
           3              2                  3          3
           4              2                  5          5

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P759.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S759
    def fee (z : Nat) := z+1-z%2
    theorem rounded (z n : Nat) (h : z <= n) (p : n%2=1) :
        fee z <= n  /\  1 <= fee z  /\  z <= fee z := by unfold fee; omega
    theorem add (L : List (Nat  x  Nat))
        (h : forall  p  in  L, p.1 <= p.2  /\  p.2%2=1) :
        (L.map (fun p => fee p.1)).sum <= (L.map Prod.snd).sum := by
      induction L with
      | nil => simp
      | cons p L ih =>
        have x := h p (by simp)
        exact Nat.add_le_add (rounded _ _ x.1 x.2).1
          (ih (fun q r => h q (by simp [r])))
    #print axioms rounded
    #print axioms add
    end S759

