# Exterior double contacts and a twin-row bound on parity support

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Assume equality of transposition totals and even counts modulo two on each table. If the nonedge multiplicity matrix is nonzero modulo two, its row support contains at least 102 vertices. The proof combines two binary distance estimates with local row repetitions. If all active columns weigh at least 56, there are also at least 102 copies.

## 1   Dependencies read from exterior points

Let X be the hypothetical Moore graph of degree 57 and diameter two with adjacency A. Let Z be the parity matrix of nonedge copy counts and U its active rows, of size u. By Study 647 the matrix M equal to AZ satisfies the following and vanishes on the diagonal and host edges.

    Z = M + M^t       AM = M       MA = 0       supp M within U x U

If an exterior w meets U only at x, its M row is the nonzero Z row of x, impossible. If it meets exactly x and z, their rows in Z coincide. We call these twins. Equality means coordinatewise equality in the full host labeling.

## 2   Twins in both directions

Symmetry gives equality of the corresponding Z columns. Left multiplication by A gives identical M columns. The identity with the transpose then gives identical M rows as well. Consequently z avoids both the row and the column support of M at x by diagonal vanishing.

Fix x with internal degree q and exterior degree n. Let f count exterior neighbors touching exactly two active points. Each supplies a new twin. Different directions produce distinct points nonadjacent to x. Each remaining exterior neighbor contributes at least two new points.

    q+n = 57       u >= 1 + q + f + 2(n-f)       u+q+f >= 115

## 3   Positions excluded from both supports

Call x joint if its row and column of M are both active. Write a,b for their weights, i for the union size and k for the Z weight. Both a and b are at least 58 by Study 647. Coordinatewise exclusive addition gives the first relation. The union avoids x, its internal neighborhood and the f twins, three disjoint sets.

    2i = a+b+k       u >= 1+q+f+i
    2u >= 116+i       4u >= 348+k

The exterior double contacts eliminate q. Even a very small internal degree leaves positions that must be occupied by twins.

## 4   When a joint vertex must exist

Nonzero Z implies nonzero M. A nonzero column has weight at least 58, giving at least 58 active rows. Likewise at least 58 columns are active. Their index sets intersect if u is below 116. Larger u already suffices.

At a joint point with k at least 58, four times u is at least 406, so u is at least 102. Otherwise k is even from 2 through 56 and the odd-neighborhood bound of Study 647 gives u at least 113. A one-sided vertex need not satisfy the union bound.

## 5   Converting support to copies

Let t(x) count copies at x and P count all copies. A copy at x has six remote points so k is at most six times t. If every active column weighs at least 56, each active vertex costs at least ten incidences. Therefore

    10P >= sum_{x in U} t(x) >= 10u >= 1020

For u at most 112 the weight hypothesis is automatic, since the odd-neighborhood bound forces k at least 58. Larger support requires a separate price for light columns.

## 6   Verification and boundary

Lean checks exterior charging, union arithmetic, 28 small weights and incidence totals. The program tests all degrees at critical weight 58. Feasibility in a table denotes only passage of a necessary test.

## Joint support constraints

Union size, twin bound, odd-neighborhood bound and combined result.

       k   union    twins       odd     total
       2      59       88       113       113
       4      60       88       217       217
       6      61       89       313       313
       8      62       89       401       401
      10      63       90       481       481
      12      64       90       553       553
      14      65       91       617       617
      16      66       91       673       673
      18      67       92       721       721
      20      68       92       761       761
      22      69       93       793       793
      24      70       93       817       817
      26      71       94       833       833
      28      72       94       841       841
      30      73       95       841       841
      32      74       95       833       833
      34      75       96       817       817
      36      76       96       793       793
      38      77       97       761       761
      40      78       97       721       721
      42      79       98       673       673
      44      80       98       617       617
      46      81       99       553       553
      48      82       99       481       481
      50      83      100       401       401
      52      84      100       313       313
      54      85      101       217       217
      56      86      101       113       113
      58      87      102         1       102
      60      88      102         0       102
      62      89      103         0       103
      64      90      103         0       103
      66      91      104         0       104
      68      92      104         0       104
      70      93      105         0       105
      72      94      105         0       105
      74      95      106         0       106
      76      96      106         0       106
      78      97      107         0       107
      80      98      107         0       107
      82      99      108         0       108
      84     100      108         0       108
      86     101      109         0       109
      88     102      109         0       109
      90     103      110         0       110
      92     104      110         0       110
      94     105      111         0       111
      96     106      111         0       111
      98     107      112         0       112
     100     108      112         0       112
     102     109      113         0       113
     104     110      113         0       113
     106     111      114         0       114
     108     112      114         0       114
     110     113      115         0       115
     112     114      115         0       115
     114     115      116         0       116

## Critical weight 58

Only excluded positions are tested. Pairs show degree and required twins.

       u    cases          first           last
      90        0             []             []
      91        0             []             []
      92        0             []             []
      93        0             []             []
      94        0             []             []
      95        0             []             []
      96        0             []             []
      97        0             []             []
      98        0             []             []
      99        0             []             []
     100        0             []             []
     101        0             []             []
     102       15      [(0, 13)]      [(14, 0)]
     103       16      [(0, 12)]      [(15, 0)]
     104       17      [(0, 11)]      [(16, 0)]
     105       18      [(0, 10)]      [(17, 0)]
     106       19       [(0, 9)]      [(18, 0)]
     107       20       [(0, 8)]      [(19, 0)]
     108       21       [(0, 7)]      [(20, 0)]
     109       22       [(0, 6)]      [(21, 0)]
     110       23       [(0, 5)]      [(22, 0)]
     111       24       [(0, 4)]      [(23, 0)]
     112       25       [(0, 3)]      [(24, 0)]
     113       26       [(0, 2)]      [(25, 0)]
     114       27       [(0, 1)]      [(26, 0)]
     115       28       [(0, 0)]      [(27, 0)]
     116       29       [(0, 0)]      [(28, 0)]

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P648.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S648
    theorem exteriorTwins (u q n f : Nat)
        (a : q+n = 57) (b : f <= n)
        (c : q + 1 + f + 2*(n-f) <= u) : 115 <= u+q+f := by omega
     
    theorem twinUnion (u q f i k a b : Nat)
        (x : 58 <= a) (y : 58 <= b)
        (j : 2*i = a+b+k) (disjoint : q+1+f+i <= u)
        (z : 115 <= u+q+f) : 348+k <= 4*u := by omega
     
    theorem jointExists (r c u : Nat) (h : 58 <= r)
        (j : 58 <= c) (small : u < 116)
        (disjoint : r+c <= u) : False := by omega
     
    theorem smallK : forall  i : Fin 28, 112 <=
        (2*i.val+2)*(58-(2*i.val+2)) := by decide +kernel
     
    theorem order (u k : Nat) (active : 0 < k)
        (e : k%2=0) (gap : k*(58-k)+1 <= u)
        (twin : 348+k <= 4*u) : 102 <= u := by
      by_cases h : 58 <= k
      * omega
      let i : Fin 28 := <(k-2)/2, by omega>
      have j : 2*i.val+2 = k := by dsimp [i]; omega
      have s := smallK i
      rw [j] at s
      omega
     
    theorem cost (u p : Nat) (h : 102 <= u)
        (j : 10*u <= 10*p) : 102 <= p := by omega
     
    theorem rowCost (k t : Nat) (a : 56 <= k)
        (b : k <= 6*t) : 10 <= t := by omega
    #print axioms exteriorTwins
    #print axioms twinUnion
    #print axioms jointExists
    #print axioms smallK
    #print axioms order
    #print axioms cost
    #print axioms rowCost
    end S648

