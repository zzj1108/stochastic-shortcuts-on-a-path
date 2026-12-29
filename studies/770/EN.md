# A lower bound of 1208 for positive odd support

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical diameter-two Moore graph of degree 57, if any nonedge has an odd number of even transports then at least 1208 do.

## II   Covering both graphs

Suppose B is between one and 1206. Write H for the odd graph and D for the binary restriction of adjacency times H to host edges. The nontrivial cut estimate of Studies 660 and 720 requires at least 1425 odd pairs for asymmetry. Thus D is symmetric.

Take W where direction degree reaches twelve or odd degree exceeds direction degree plus 54. Studies 751 to 760 provide root charges and two constraints on zero rows. Studies 761 and 762 make W a common cover. Studies 766 to 768 give

    |W| <= 24

Study 769 even lowers this to 22. The bound 24 suffices.

## Reading back a small cover

Study 663 recovers a directed square matrix from private neighbours outside W. By Study 664 any nonadjacent entry would require distinct partners for at least 58 minus w private neighbours with at most w minus two choices. Only host edges remain. Study 665 uses bilateral cancellation to recover zero directions and empty H, a contradiction.

Study 651 gives even B, so the next candidate is 1208. This restricts positive support only. Empty support remains possible.

## Scope of verification

Lean combines the budgets and parity. Common-cover recovery uses Studies 663 to 665.

Test every even value from 872 to 1206 against all possible cover sizes and report surviving pairs by interval.

## Previously admissible odd counts

Test every even value from 872 to 1206 against all possible cover sizes and report surviving pairs by interval.

      first    last    sizes tried   pairs left
        872     894          1414            0
        896     918          1462            0
        920     942          1510            0
        944     966          1558            0
        968     990          1606            0
        992    1014          1654            0
       1016    1038          1702            0
       1040    1062          1750            0
       1064    1086          1798            0
       1088    1110          1846            0
       1112    1134          1894            0
       1136    1158          1942            0
       1160    1182          1990            0
       1184    1206          2038            0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P770.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S770
    structure Record (B : Nat) where
      w : Nat
      K : Nat
      rigidity : 30 <= w
      small : 12*w <= K
      degree : K <= 2*B
      pairs : 2*K <= 2*B+w*(w-1)
      primary : 792*w <= 11*K+5*(w*(w-1))
      mixed : 432*w <= 24*B+w*(w-1)
    theorem grid : forall  i : Fin 202, 30 <= i.val  -> 
        let w := i.val
        let M := w*(w-1)
        26532+21*M < 1584*w  \/  26532+5*M < 792*w  \/  28944+M < 432*w := by 
        decide +kernel
    theorem floor (B : Nat) (p : 0 < B) (e : B%2=0)
        (data : 0 < B  ->  B <= 1206  ->  Record B) : 1208 <= B := by
      by_cases q : B <= 1206
      * obtain <w,K,r,s,d,t,a,b> := data p q
        have h := grid <w,by omega> r
        dsimp only at h
        omega
      * omega
    #print axioms grid
    #print axioms floor
    end S770

