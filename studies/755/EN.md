# Exact local slack for double cancellation

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A zero V row cancels a neighbour sum and forces direction replication. Separating the two costs yields a partition rule at equality.

## I   Transport parity and local cancellation

Suppose x neighbours z with zero V row. Study 751 forces zero row in AH. Add H rows at neighbours of z in integers before reducing parity. Every coordinate count n is even, at least two whenever the root row has a one.

Write b for the root bit. Sum half the difference between n and twice b to obtain u. Study 753 also gives k(z) at least d(x), with extra entries w from other centres.

    c(z)+k(z) = 2k(x)+d(x)+2u+w

## Reconstructing equality

When u is zero the remaining supports partition the root support disjointly, allowing empty parts. Any occurrence outside it forces positive u. If w also vanishes, the odd partners of z are precisely the direction neighbours of x.

This tests individual records. Even using just nonnegativity, retaining d changes the cover threshold later.

## Scope of verification

Lean checks even coordinate slack and aggregation of the costs.

Enumerate a four-bit root and three companions with the last forced by cancellation. Record minima and equality counts.

## Slack distribution at zero sum

Enumerate a four-bit root and three companions with the last forced by cancellation. Record minima and equality counts.

     root mask    weight    minimum    equality cases
             0         0          0                 1
             1         1          2                 3
             2         1          2                 3
             3         2          4                 9
             4         1          2                 3
             5         2          4                 9
             6         2          4                 9
             7         3          6                27
             8         1          2                 3
             9         2          4                 9
            10         2          4                 9
            11         3          6                27
            12         2          4                 9
            13         3          6                27
            14         3          6                27
            15         4          8                81

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P755.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S755
    theorem coord (n b : Nat) (p : n%2=0) (q : b <= 1) (r : b <= n) :
        exists  u : Nat, n=2*b+2*u := by
      exact <n/2-b,by omega>
    theorem exactSlack (c a k d u w : Nat) (p : c=2*k+2*u) (q : a=d+w) :
        2*k+d <= c+a  /\  (c+a=2*k+d  iff  u=0  /\  w=0) := by omega
    #print axioms coord
    #print axioms exactSlack
    end S755

