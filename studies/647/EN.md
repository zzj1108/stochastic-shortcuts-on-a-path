# Two orientations of a nonzero parity matrix and a forbidden interval of column weights

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Suppose transposition totals and even permutation counts agree modulo two on every nonedge, and some pair lies in an odd number of Petersen copies. The active rows must simultaneously accommodate vectors in two binary eigenspaces of adjacency. We give two local distance estimates and a gap in possible column weights.

## 1   The asymmetric part of the identity

Let X be the hypothetical simple graph of parameters (3250,57,0,1) with adjacency A. Let Z record Petersen multiplicities modulo two on nonedges and be zero elsewhere. Its nonzero rows form U of size u. Work over the binary field. Study 640 derives the middle identity from per-table parity agreement.

    A^2 = A + J        Z = AZ + ZA        ZJ = JZ = 0

The final identity holds because a copy contributes six remote points at each vertex. Set M equal to AZ. Its columns outside U vanish, and the identity between Z and the sum of M and its transpose also kills rows outside U.

    AM = M        MA = 0

The square of A gives the first equation. Left multiplication of the exchange identity gives the second. M vanishes on edges. A copy containing one endpoint and a different neighbor of the other must contain their center and contributes exactly two such neighbors. The diagonal vanishes too.

## 2   Two distance bounds

If the indicator of D is fixed or killed by A, each exterior point has even degree into D. Choose x in D with a neighbors inside. Its remaining 57 minus a neighbors must each meet another point of D, distinct from all previously counted points by girth. Thus a nonempty D has at least 58 points.

In the kernel we can add a. Every internal neighbor also needs a second internal neighbor, again producing distinct new points. A kernel word of weight exactly 58 must therefore be independent. A fixed word of weight 58 has odd internal degrees and every exterior point touches at most two internal points. Indeed, rooting at any incident point leaves no spare position.

## 3   Vertices active in both directions

Write k for the weight of column x of Z and q for the degree of x inside U. The row and column of M at x differ on exactly k points. If both are nonempty, their union has size at least 58 plus half k. They avoid x and its neighbors, giving

    u >= 59 + q + k/2

With only one active direction k is at least 58. Thus an active point with k below 58 contributes in both directions. No symmetry of M was assumed.

## 4   How a small column forces high internal degree

Let B support column x of Z. Every point outside U has even degree into B because M is supported on U. Each b in B thus has at most k minus one exterior neighbors. Each requires a second member of B, which cannot be repeated for two such neighbors.

    degree_U(b) >= 58-k

Further, writing m(y) for the degree of y into B, count single incidences and ordered pairs to obtain

    wt(M[:,x]) >= sum m(y) - sum m(y)(m(y)-1) >= k(58-k)

## 5   Endpoints and weight intervals

Since the diagonal of M vanishes, the last bound plus one still does not exceed u. If u is at most 216, every active column has weight two or at least 54. Every even weight from 4 through 52 has product at least 216.

For weight two, the two points lie in the same branch of x by evenness within each branch. They are nonadjacent. Their 112 neighbors other than the common center are in U and differ from them and from x, giving u at least 115.

## 6   Verification

Lean checks small-column budgets, forbidden weights and endpoint counts. The program checks both projections on every two-point vector in the degree-three and degree-seven examples. The matrix identities and girth counts are proved above.

## Column weights and internal degrees

Odd neighborhood, support floor and degree requirement per partner.

       k    odd>=       u>=    degree>=
       2      112       115         56
       4      216       217         54
       6      312       313         52
       8      400       401         50
      10      480       481         48
      12      552       553         46
      14      616       617         44
      16      672       673         42
      18      720       721         40
      20      760       761         38
      22      792       793         36
      24      816       817         34
      26      832       833         32
      28      840       841         30
      30      840       841         28
      32      832       833         26
      34      816       817         24
      36      792       793         22
      38      760       761         20
      40      720       721         18
      42      672       673         16
      44      616       617         14
      46      552       553         12
      48      480       481         10
      50      400       401          8
      52      312       313          6
      54      216       217          4
      56      112       113          2
      58        0        59          0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P647.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S647
    theorem noShortRow (k : Nat)
        (ks : k <= 57) (p : 57*k <= k*(k-1)) : k = 0 := by
      by_cases h : k = 0
      * exact h
      have a := Nat.mul_le_mul_left k (show k-1 <= 56 by omega)
      rw [Nat.mul_comm 57 k] at p
      omega
     
    theorem rowSupport (k : Nat) (a : 0 < k) (b : k <= 57)
        (inside outside : Nat) (i : inside + outside = 57)
        (j : outside <= k-1) : 58-k <= inside := by omega
     
    theorem block (s k u : Nat) (h : k * (58-k) <= s)
        (j : s+1 <= u) : k*(58-k)+1 <= u := by omega
     
    theorem smallSupport : forall  i : Fin 26,
        216 <= (2*i.val+4)*(58-(2*i.val+4)) := by decide +kernel
     
    theorem largeRow (u k : Nat) (a : u <= 216) (b : k >= 4)
        (c : k % 2 = 0) (d : k*(58-k)+1 <= u) :
        54 <= k := by
      by_cases h : k >= 54
      * exact h
      let i : Fin 26 := <(k-4)/2, by omega>
      have r : 2*i.val+4 = k := by dsimp [i]; omega
      have t := smallSupport i
      rw [r] at t
      omega
     
    theorem pairCount (w u : Nat) (c : w = 112)
        (d : w+3 <= u) : 115 <= u := by omega
     
    theorem zeroProduct (a b c : Bool) :
        ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by cases a <;> cases b <;> cases c <;>
         decide
    #print axioms noShortRow
    #print axioms rowSupport
    #print axioms block
    #print axioms smallSupport
    #print axioms largeRow
    #print axioms pairCount
    #print axioms zeroProduct
    end S647

