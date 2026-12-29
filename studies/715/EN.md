# Minimum cost and equality for two light endpoints

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

An odd edge with both degrees at most 28 costs at least 870 odd tables under symmetric directions. Equality requires each end to have as many internal neighbours as its odd degree, each such neighbour of odd-table degree two.

## II   Adaptive covers of odd tables

Orient the edge from x to y as in Study 714. Write k and l for endpoint degrees, K for the degree sum over host neighbours of x and q for the number with positive degree. Relax l to 28 and use direction degree d at most q.

    2B >= 1740-2k+K+(30-q)_+ (k-d)

Above k the cost K is already at least twice q and strictly sufficient. Below k, q is at most 27, so the product pays at least three times the gap, exceeding the missing twice-gap. Only q equal to k permits equality. The last factor then forces d equal to k.

Reversing the root gives the other endpoint. The coefficient when relaxing the partner degree is positive, so equality forces both degrees to be 28. Every internal neighbour then meets the root in the direction graph.

## Scope of verification

Lean checks the integer minimum and its equality constraints.

Set partner degree to 28 and compare both adjacent counts and the price of one missing direction.

## Moving away from the minimizer

Set partner degree to 28 and compare both adjacent counts and the price of one missing direction.

      k      q=k-1     q=k     q=k+1    d=k-1
      2       1767    1740      1742     1768
      4       1765    1740      1742     1766
      6       1763    1740      1742     1764
      8       1761    1740      1742     1762
     10       1759    1740      1742     1760
     12       1757    1740      1742     1758
     14       1755    1740      1742     1756
     16       1753    1740      1742     1754
     18       1751    1740      1742     1752
     20       1749    1740      1742     1750
     22       1747    1740      1742     1748
     24       1745    1740      1742     1746
     26       1743    1740      1742     1744
     28       1741    1740      1742     1742

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P715.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S715
    theorem minimumCost (B k K q d : Nat) (r : k <= 28)
        (a : 2*q <= K) (b : d <= q)
        (p : 1740+K+(30-q)*(k-d) <= 2*B+2*k) :
        870 <= B  /\  (B=870  ->  q=k  /\  d=k  /\  K=2*q) := by
      by_cases h : q <= 27
      * have t := Nat.mul_le_mul_right (k-d) (show 3 <= 30-q by omega)
        omega
      by_cases u : q=28
      * rw [u] at p; omega
      * omega
    #print axioms minimumCost
    end S715

