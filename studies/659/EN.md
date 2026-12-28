# Remote pairings beside a direction cycle and a lower bound of 76 copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two, at most six odd corrections and nonempty directions force at least 76 Petersen copies. We bound the number of high internal degrees, locate possible centers for pairs of remote points and count additional incidences at cycle vertices.

## 1   Fixing three neighborhood samples

Use Study 658. The direction cycle C has length five or six. Let U be the active rows of the even-count parity matrix H and u its size. For three fully active groups select 54 points each from X(i), forming a set S of size 162. Each x in S has one cycle neighbor i, and its H column equals its copy parity column.

Let q count host neighbors in U. Write W(j) for off-cycle points of q at least j, whether or not they belong to U. Any off-cycle point meets at most three members of S since it has at most one neighbor per group.

Suppose P is at most 75. By Study 658, u is at most 756. If W(34) contains 70 points, their incidence counts z in U sum to at least 2380 with second factorial moment at most 4830. The following integer tangent contradicts these values.

    6z <= z(z-1)+12       14280 > 4830 + 12(756)

## 2   Two degree thresholds

All the low-incidence partners of Study 658 lie in C or W(34). Hence u is at most three times P plus 69 plus 12, or 306. Eleven members of W(34) would have neighborhood union at least 319. Thus at most ten remain and u is at most 247. Three members would still have at least 31 neighbors each in U outside S, with union at least 90, contradicting u at most 247.

    size W(34) <= 2

For each x in S with copy incidence t at most four, column weight k is at most 24. The error column of Study 655 involves only the closed neighborhoods of the two cycle neighbors of i because x meets the cycle just at i. The exterior loss in Study 658 drops from six to two. Every off-cycle column partner b satisfies

    q(b) >= 57-(k-1)-2 >= 32

## 3   At most nine low-incidence vertices

If t is at most three the remote overlap bound gives k at least six. Partners lie in C without i and at most two members of W(34). At least four are on the cycle. Only the two cycle neighbors of i can lie below direction i. At least two other cycle partners are at cycle distance at least two from i.

There are two or three such farther cycle vertices and their mutual cycle distances are at most two. They cannot pair within a direction of x. Adjacent vertices have no center and distance-two pairs have their only center on the cycle away from i. Nor can they pair with a cycle neighbor of i. By branch parity of the true copy column they need different off-cycle partners.

Thus fewer than two members of W(34) preclude low incidence. Otherwise at most three times two far-cycle and external pairs are available per group. Each determines a center a distinct from i and then determines x as the unique common neighbor of a and i. At least two pairs are spent per low point. There are at most three per group, nine in all.

## 4   Charging the cycle for fourfold points

Let w be the size of W(32), initially at most four. If a point in a group with incidence at most four has a partner off direction i, that branch supplies a pair. Two cycle partners must be opposite on a hexagon, with at most two such pairs after removing i. Mixed pairs number at most five times w and external pairs at most w choose two. The common center still determines x. Thus across three groups there are at most

    f = 3(2+5w+w(w-1)/2)

This includes all low-incidence points. At each remaining fourfold point every odd remote point is under i. If just one copy selects i, exactly two remote points are odd. The four six-sets have 24 occurrences and need at least eleven pair intersections counted with multiplicity, since each cancellation of two requires at least one.

The copy selecting i has two unrepeated leaves. If any other leaf occurs three or more times, its pair count exceeds the floor of half its multiplicity by at least two. The six intersections have capacity only twelve, insufficient for eleven plus two. Thus the four remaining leaves repeat at most once each. This copy contributes at most four intersections and the other three pairs at most six, still short of eleven.

At least two copies therefore use i. One copy at i can supply at most three such x, permitting an additional two thirds of a cycle incidence per fourfold point. A point of incidence at least five pays from its own surplus instead.

## 5   Three disjoint charges

The base price for S is 648, allowing a loss of 27 if w is at least two. Add two thirds for at least 162 minus f points. Finally the w neighborhoods of internal degree at least 32 cover at least 29w minus w choose two points in U outside S. Removing the three charged cycle vertices still requires care with odd correction endpoints.

An odd correction endpoint without a copy could still be active. To avoid any dependence on such points, the last charge removes all cycle and split-angle vertices, at most seven positions.

    30P >= 3(648-27[w>=2]) + 2(162-f) + 3 max(0,29w-w(w-1)/2-7)

For w from zero to four the floors are 2256, 2292, 2259, 2298 and 2328. For w at least five, five neighborhoods alone force u at least 162 plus 135, or 297. This contradicts the cap of 247 in Section 2. All cases exclude P at most 75.

## 6   Checks

Lean checks capacity, overlap and final prices. The program enumerates pair candidates and overlap budgets. The passage from angle graphs to actual columns is proved here.

## Five terminal certificates

The total is scaled by three and is compared with thirty times P.

      w   skip    base   extra   total  bound
      0      6     648       0    2256     76
      1     21     648      22    2292     77
      2     39     621      50    2259     76
      3     60     621      77    2298     77
      4     84     621     103    2328     78

## Candidate pairs away from the central direction

Use cycle vertex 0. Only opposite or external pairs survive.

      d    w   pool   pairs   far-ext
      5    0     4       0        0
      5    1     5       4        2
      5    2     6       9        4
      5    3     7      15        6
      5    4     8      22        8
      6    0     5       2        0
      6    1     6       7        3
      6    2     7      13        6
      6    3     8      20        9
      6    4     9      28       12

## Overlap relaxation

Pair overlaps range from zero through two. Joint realizability is not imposed.

      t   floor  patterns
      1       6        1
      2       8        1
      2      10        1
      2      12        1
      3       6        1
      3       8        3
      3      10        6
      3      12        7
      3      14        6
      3      16        3
      3      18        1
      4       0        1
      4       2        6
      4       4       21
      4       6       50
      4       8       90
      4      10      126
      4      12      141
      4      14      126
      4      16       90
      4      18       50
      4      20       21
      4      22        6
      4      24        1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P659.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S659
    theorem capA (u h : Nat) (a : u <= 756)
        (b : 70*34 <= h) (c : 6*h <= 70*69+12*u) : False := by omega
    theorem capB (u : Nat) (a : u <= 306)
        (b : 11*34 <= u+55) : False := by omega
    theorem capC (u : Nat) (a : u <= 247)
        (b : 162+3*31 <= u+3) : False := by omega
    theorem low (n e : Nat) (a : 2*n <= e)
        (j : e <= 3*2) : n <= 3 := by omega
    theorem four (p : Nat) (a : 11 <= p)
        (b : p <= 4+3*2) : False := by omega
     
    def exceptions (w : Nat) := 3*(2+5*w+w*(w-1)/2)
    def price (w : Nat) :=
      3*(648-(if w < 2 then 0 else 27)) +
      2*(162-exceptions w)+3*(29*w-w*(w-1)/2-7)
     
    theorem certificate : forall  i : Fin 5, 2250 < price i.val := by decide 
        +kernel
    theorem large (u : Nat) (h : u <= 247) (j : 162 + 5*29 <= u+10) : False := by 
        omega
    theorem final (p w : Nat) (a : w < 5)
        (b : price w <= 30*p) : 76 <= p := by
      have h := certificate <w,a>
      change 2250 < price w at h
      omega
    #print axioms capA
    #print axioms capB
    #print axioms capC
    #print axioms low
    #print axioms four
    #print axioms certificate
    #print axioms large
    #print axioms final
    end S659

