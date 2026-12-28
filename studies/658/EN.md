# Neighborhood rectangles on a direction cycle and three rounds of support compression

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two with at most six odd corrections and nonzero direction matrix, the Petersen count P is at least 53. Both the pentagon and hexagon cases force at least 162 distinct vertices to have nonzero parity columns unaffected by odd corrections.

## 1   An all-ones rectangle in the error

Use the notation of Study 655, with H for even transport counts modulo two, Z for copy parity, R for odd corrections and D for the direction graph. The latter is a single cycle of length five or six with vertex set C. Let U of size u be the active vertices of H. Write A for host adjacency.

    H = Z + R        H + AH + HA = (I+A)D(I+A)

At each cycle vertex i take X(i) to be its outside neighbors touching only this cycle vertex, excluding all R endpoints. The sets are disjoint. On a pentagon each outside vertex touches at most one cycle vertex and at most one of 55 external neighbors is removed for the split angle. On a hexagon an exterior common neighbor is possible only for opposite vertices and is unique if present. All R endpoints then lie on the cycle.

Each set thus has at least 54 points. For each cycle edge ij the right side is one throughout the product of their groups, since each closed neighborhood meets the cycle in a single position.

## 2   From rectangles to a vertex cover

If x in X(i) and y in X(j) both lie outside U, the corresponding row and column vanish and the left side at xy is zero, a contradiction. Thus at least one full group is active for every cycle edge. Such endpoints form a vertex cover. Each covers at most two edges, so at least three entire groups are active.

    size of three full groups >= 3(54) = 162

Every such vertex avoids R endpoints and its H column is its Z column. Thus it occurs in a copy. More generally R has at most six endpoints since it is an even-degree graph with six edges. Therefore u is at most ten times P plus six.

## 3   Losses in internal degree

Take an active x outside the correction endpoints with at most three copies. Its H column support B has at most eighteen elements. For b in B outside C consider neighbors y of b outside U. If y avoids the closed neighborhoods of C, the error row at y vanishes and y must meet another member of B. This costs at most seventeen neighbors.

For each cycle point j the neighborhood of b meets the closed neighborhood of j at most once, at j if adjacent and at the unique center otherwise. Thus we lose at most six more, giving

    degree_U(b) >= 57-17-6 = 34

Take W of size w to be the union of these column supports outside the cycle. The load argument of Study 650 applies to U outside the cycle, R endpoints and W. Every surviving remote point of a priced low-incidence point still belongs to W or the cycle.

    u <= 3P+w+12       162 <= 3P+w

The second inequality prices just the three full groups. Cycle and odd-correction endpoints were already excluded, saving the twelve.

## 4   Iterative tightening

Suppose P is at most 52, giving u at most 526. Any j points of W have internal neighborhood union at least 34 times j less the number of pairs. Successive substitutions give

    j=24     816-276 = 540 > 526      w <= 23      u <= 191
    j=7      238-21  = 217 > 191      w <= 6       u <= 174
    j=6      204-15  = 189 > 174      w <= 5

Each test selects an arbitrary subfamily of j members. The quadratic bound need not be monotone over all j. Pricing the three groups now requires 162 at most 156 plus five, impossible.

## 5   Limits and verification

Even corrections are unrestricted. The cycle comes from the direction matrix of odd corrections. An arbitrary host pentagon need not play this role. Lean checks the rectangle conflict, cover capacity and integer bounds. The program enumerates all vertex covers of both cycles and repeats the support iteration.

## All vertex covers of the direction cycle

Cycle order for bits. Last column assumes at most six off-cycle hubs.

      n   mask  chosen   points  price
      5     11      3      162       52
      5     13      3      162       52
      5     15      4      216       70
      5     21      3      162       52
      5     22      3      162       52
      5     23      4      216       70
      5     26      3      162       52
      5     27      4      216       70
      5     29      4      216       70
      5     30      4      216       70
      5     31      5      270       88
      6     21      3      162       52
      6     23      4      216       70
      6     27      4      216       70
      6     29      4      216       70
      6     31      5      270       88
      6     42      3      162       52
      6     43      4      216       70
      6     45      4      216       70
      6     46      4      216       70
      6     47      5      270       88
      6     53      4      216       70
      6     54      4      216       70
      6     55      5      270       88
      6     58      4      216       70
      6     59      5      270       88
      6     61      5      270       88
      6     62      5      270       88
      6     63      6      324      106

## Iterated compression

Update support and hub caps successively at the candidate copy count.

      P      u     w  capacity
     30    105     3        93
     31    108     3        96
     32    111     3        99
     33    114     3       102
     34    117     3       105
     35    120     3       108
     36    123     3       111
     37    126     3       114
     38    130     4       118
     39    133     4       121
     40    136     4       124
     41    139     4       127
     42    142     4       130
     43    145     4       133
     44    148     4       136
     45    151     4       139
     46    154     4       142
     47    157     4       145
     48    161     5       149
     49    164     5       152
     50    167     5       155
     51    170     5       158
     52    173     5       161
     53    176     5       164
     54    179     5       167
     55    182     5       170
     56    185     5       173

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P658.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S658
    theorem privateEntry (h ah ha : Bool)
        (e : (h ^^ ah ^^ ha) = true)
        (x : h = false  /\  ha = false)
        (y : ah = false) : False := by simp [x.1,x.2,y] at e
     
    theorem cover (l r : Nat) (n : 5 <= l)
        (x : l <= 2*r) : 3 <= r := by omega
     
    theorem capacity (u p : Nat) (h : u <= 10*p+6)
        (k : p <= 52) : u <= 526 := by omega
     
    theorem firstHub (u : Nat) (h : u <= 526)
        (j : 24 * 34 <= u + 276) : False := by omega
     
    theorem bootstrap (u p w : Nat) (a : w <= 23)
        (b : u <= 3*p+w+12) (c : p <= 52) : u <= 191 := by omega
     
    theorem secondHub (u : Nat) (h : u <= 191)
        (j : 7*34 <= u+21) : False := by omega
     
    theorem privatePrice (p w : Nat) (a : w <= 5)
        (b : 3*54 <= 3*p+w) : 53 <= p := by omega
     
    theorem secondPass (p u : Nat) (h : p <= 52)
        (j : u <= 3*p+23+12) : u <= 191 := by omega
     
    theorem finalPass (p w : Nat) (a : w <= 6)
        (b : 3*54 <= 3*p+w) : 52 <= p := by omega
    theorem thirdPass (p u : Nat) (a : p <= 52) (b : u <= 3*p+6+12) (j : 6*34 <= 
        u+15) : False := by omega
    #print axioms thirdPass
    #print axioms privateEntry
    #print axioms cover
    #print axioms capacity
    #print axioms firstHub
    #print axioms bootstrap
    #print axioms secondHub
    #print axioms privatePrice
    #print axioms secondPass
    #print axioms finalPass
    end S658

