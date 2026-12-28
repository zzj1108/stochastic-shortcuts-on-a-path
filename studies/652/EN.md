# An edge-cut constraint and a threshold of 128 odd tables

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

No swap balance is assumed. In a hypothetical degree-57 Moore graph of diameter two, if any separated table has an odd number of even transports, at least 128 tables do. We extend the shortened-code argument to longer supports and eliminate all inexpensive rank-two shapes by a small cut in the host.

## 1   An extra condition on edges

Use the odd-table matrix H of Study 651, with B edges and s active vertices, and write A for host adjacency. Initially work over the binary field. As in Study 639 let C be the concurrent parity term, L the symmetric switched edge matrix and g its row-sum vector.

    H = C + AL + LA        A^2 = A + J

C has even row weights within each neighborhood since every odd triple with the fixed point contributes twice. Thus AC and CA vanish on edges. The same holds for AL and LA by triangle exclusion. Expanding on each host edge xy gives

    (AH+HA)(xy) = (JL+LJ)(xy) = g(x)+g(y)

The nonedge of each odd table has a unique center and can toggle only its two incident path edges. Thus the cut defined by g has size at most 2B.

## 2   At most ten vertices on the smaller side

Suppose B is positive and below 128. By Study 651 it is even and at most 126. Over the reals, on the orthogonal complement of constants, adjacency squared plus adjacency equals 56 times the identity. The largest eigenvalue there is at most seven.

Center the indicator of the smaller side and use the quadratic form of 57I minus A. For the smaller size m we get

    25m <= 50m(3250-m)/3250 <= cut <= 252

Thus m is at most ten. Complement g if necessary to label the smaller side one.

## 3   Extending the rank-two reduction to 126

Write d for the dimension of the shortened adjacency kernel and r for the rank of H. Study 651 gives

    r <= 2d        3s <= 2B + 2r        s <= B

For s from 87 to 101, three independent words would give seven nonzero words of total weight at least 406 and at most four times 101. Thus d is at most two and twice B at least 253. For s from 102 to 114, d is at most six and twice B at least 282. Both contradict the assumption.

If s is at least 115, impose zeros on the excess coordinates. At most s minus 115 dimensions are lost. The remaining code still has distance at least 58 and dimension at most six. Thus

    d <= s-109        2B >= 436-s        3B >= 436

Only the rank-two regime below 87 remains.

## 4   The smaller part has size two

Study 651 makes the active graph complete tripartite with a possibly empty class. Class sizes have the same parity, and three odd sizes give odd B. With three positive even parts, moving excess from the smaller two to the largest reduces the edge count. The minimum is still four times s minus twelve, too large.

Thus we have a complete bipartite graph with even parts of total at least 58. A smaller part of at least four would give at least 216 edges. Write a,b for its two members and D for the larger part of at least 56 points.

## 5   The two center paths must coincide

Take x in D. It is nonadjacent to a,b in the host. Among the 57 incident edges, AH plus HA can be one only at the centers leading to a,b. Indeed a neighbor y outside D has zero H row because it cannot be a or b. If y belongs to D, its row contributes nothing since x misses a,b.

Thus x cannot be on the smaller side or at least 48 edges would cross. If its centers differ, both are inactive vertices on the smaller side. Each has at least 47 neighbors on the larger side, necessarily active since an edge between two inactive vertices cannot cross. The two neighborhoods overlap at most once, forcing s at least 93, impossible.

The centers coincide for every x. The unique common neighbor of a,b must then meet them and all of D, exceeding degree 57. This completes the contradiction.

## 6   Verification scope

Lean checks rank ranges, part sizes, cut capacity and center budgets. The program extends the dimension estimates through 146. Spectral estimates, the matrix expansion and path interpretation are proved here.

## Code dimension and edge count

Each coordinate above length 115 can cost one dimension.

       s      d      r     B>=
      87      2      4     128
      88      2      4     128
      89      2      4     130
      90      2      4     132
      91      2      4     134
      92      2      4     134
      93      2      4     136
      94      2      4     138
      95      2      4     140
      96      2      4     140
      97      2      4     142
      98      2      4     144
      99      2      4     146
     100      2      4     146
     101      2      4     148
     102      3      6     148
     103      3      6     150
     104      3      6     150
     105      3      6     152
     106      3      6     154
     107      3      6     156
     108      3      6     156
     109      4      8     156
     110      4      8     158
     111      4      8     160
     112      4      8     160
     113      5     10     160
     114      5     10     162
     115      6     12     162
     116      7     14     160
     117      8     16     160
     118      9     18     160
     119     10     20     160
     120     11     22     158
     121     12     24     158
     122     13     26     158
     123     14     28     158
     124     15     30     156
     125     16     32     156
     126     17     34     156
     127     18     36     156
     128     19     38     154
     129     20     40     154
     130     21     42     154
     131     22     44     154
     132     23     46     152
     133     24     48     152
     134     25     50     152
     135     26     52     152
     136     27     54     150
     137     28     56     150
     138     29     58     150
     139     30     60     150
     140     31     62     148
     141     32     64     148
     142     33     66     148
     143     34     68     148
     144     35     70     146
     145     36     72     146
     146     37     74     146

## Smaller part of a rank-two graph

Only parity and length constraints enter here.

       m      n    edges    below 128
       2     56      112         True
       4     54      216        False
       6     52      312        False
       8     50      400        False
      10     48      480        False
      12     46      552        False
      14     44      616        False
      16     42      672        False
      18     40      720        False
      20     38      760        False
      22     36      792        False
      24     34      816        False
      26     32      832        False
      28     30      840        False
      30     30      900        False
      32     32     1024        False
      34     34     1156        False
      36     36     1296        False
      38     38     1444        False
      40     40     1600        False
      42     42     1764        False

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P652.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S652
    theorem edgeCut (p q a b : Bool) :
        ((p ^^ a ^^ b) ^^ (q ^^ b ^^ a)) = (p ^^ q) := by
      cases p <;> cases q <;> cases a <;> cases b <;> decide
     
    theorem smallSide (n e : Nat) (x : 25*n <= e)
        (y : e <= 2*126) : n <= 10 := by omega
     
    theorem noTwo (s h j : Nat) (a : s <= 86)
        (b : h >= 47) (c : j >= 47) (d : h+j <= s+1) :
        False := by omega
     
    theorem long (b s d r : Nat) (h : s >= 115)
        (i : d <= s-115+6) (j : r <= 2*d)
        (l : 3*s <= 2*b+2*r) (k : s <= b) :
        146 <= b := by omega
     
    theorem caseBound (s r b : Nat)
        (small : s <= 101  ->  r <= 4) (med : s <= 114  ->  r <= 12)
        (large : s >= 115  ->  146 <= b) (lo : s >= 87)
        (cost : 3*s <= 2*b+2*r) (e : b%2=0) : b >= 128 := by omega
     
    theorem rankTwo (m n : Nat) (mpos : 0 < m)
        (e : m%2=0) (h : m <= n) (t : 58 <= m+n)
        (mild : m*n < 128) : m = 2  /\  n >= 56 := by
      by_cases j : 4 <= m
      * have a := Nat.mul_le_mul_left (m-4) (show 4 <= n by omega)
        rw [Nat.sub_mul m 4 4, Nat.sub_mul m 4 n] at a
        have r := Nat.mul_le_mul_right n j
        omega
      * omega
     
    theorem fan (b : Nat) (x : 56 <= b) (y : b+2 <= 57) :
        False := by omega
    #print axioms edgeCut
    #print axioms smallSide
    #print axioms noTwo
    #print axioms long
    #print axioms caseBound
    #print axioms rankTwo
    #print axioms fan
    end S652

