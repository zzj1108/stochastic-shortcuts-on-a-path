# A 116 bound for zero directions and the exceptional pentagon

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If the odd-table graph H is nonempty and directions vanish, Petersen count P plus odd correction count m is at least 116. Study 656 gave 102 for P plus the number of odd correction endpoints. Here corrections are counted by tables. We use exterior centres, sharper weight exclusions and copy sharing, treating a cycle of five high internal degrees separately.

## 1   Accounting conventions

Let U be the active set of size u, k the H degree of an active vertex and q its host degree into U. Studies 647, 656 and 696 give

    u >= 102      u >= 1+k(59-k)      xy in H ==> q(y) >= 58-k(x)

Reserve ten incidences per odd correction endpoint, at most ten times m by even degrees. Other points are clean and their k is at most six times copy incidence t. At t at most three each copy has at least eight minus twice t remote points unshared by another copy, giving k at least six. Costs of four, nine or ten below can be paid by real incidences or reserves.

## 2   The common centre of weight-two columns

At u at most 164, k is two or at least 58. Without light columns Study 697 finishes. Otherwise unite all light partners in W. Each has q at least 56. Three neighbourhoods would cover at least 165 points, so there are just two partners y and z. Zero directions place both partners of each light x in the same direction, so x meets their unique common centre a.

Neither partner is light. The two groups of 56 neighbours other than a lie in U, and triangle exclusion prevents them from being light. With the partners these give 114 heavy points. Write h for the heavy count.

    10(P+m) >= 4u+6h        h >= 114

This suffices from 117 onwards. For 115 use the single light column case of Study 697. At 116 only two light columns and h equal to 114 remain, with a outside U. A dirty light point has six spare reserves. Otherwise a copy through x and y contains a. If a is dirty use its own reserve. If clean its copy column is even, so the intersection argument of Study 679 forces at least four incidences. Either supplies the deficit.

## 3   Two low-degree vertices in a forest

For u from 165 to 220 light means weight two and others weigh at least 56. From 221 to 287 light means two or four and others weigh at least 54. With no light columns charge directly. Otherwise their partners W have q at least 56 and 54 respectively. The union of r neighbourhoods has at least r times the floor minus the number of pairs, giving at most four and five partners respectively.

If W induces a forest choose two vertices of internal degree at most one. Fix one, y. Each light neighbour selects two partners in one direction, neither equal to y since H uses nonedges. Their centre cannot be y. Distinct light neighbours cannot select the same pair since they would form a quadrangle with y and that centre.

Each group has at most three or six light neighbours. Deducting at most one overlap from the two groups gives at least 105 or 95 heavy points. The respective bounds are

    10(P+m) >= 4u+6(105)      10(P+m) >= 4u+5(95)

## 4   The pentagon requires separate accounting

Only the second interval permits a cycle, necessarily a pentagon W. An exterior point meets at most one cycle point because nonadjacent cycle points already have their centre on the cycle. Each same-direction pair has its centre on the cycle. Thus an exterior light point has weight two, since a cycle vertex has only two neighbours on the cycle. Five neighbourhoods of size 54 have only five possible overlaps, giving u at least 265.

Restrict to partners used by exterior light points. If empty, at least u minus five vertices are heavy. For a nonempty proper subset take a vertex of internal degree at most one there. Its q is at least 56. Deduct up to six exterior light neighbours and five cycle vertices to get at least 45 heavy points. Four times 265 plus five times 45 suffices.

If all five are used, u is at least 275. Let l and h count exterior light and heavy vertices in U, T actual copy incidences on the cycle. Dirty exterior vertices each need at most nine reserves. Each exterior light column contributes twice into the cycle, with at most twice m incidences lost to odd corrections. Hence

    4l+9h+T <= 10P+9m      2l <= 6T+2m
    30(P+m) >= 13l+27h >= 13(270)

## 5   Remaining supports and audit

From 288 through 318 weights six through eighteen are excluded, so each point costs at least four. At u at least 319 suppose P plus m at most 115, giving u at most 1150. Use W of Study 698 instead. Through 408 only weight six generates W. Nine partners cover at least 432 points, so w is at most eight.

Above that each partner has q at least 40. With 101 partners, let j count their neighbours at each point of U. Sum the integer inequality that six times j is at most j times its predecessor plus twelve to get a contradiction.

    6(101)(40) <= 101(100)+12(1150) < 24240

Thus both ranges have u minus w at least 290 and Study 698 finishes. Lean checks the costs and combination of ranges. The geometric case split is proved in the text.

## Floors under the contrary assumption

Use conservative costs in each interval. The upper support cutoff follows from the contrary assumption.

         u     argument       floor
       102     dense            116
       114     dense            116
       115     centre           116
       116     centre           116
       117     pair             116
       164     pair             134
       165     forest I         129
       220     forest I         151
       221     forest II        136
       265     cycle mix        129
       269     cycle mix        131
       270     cycle mix        131
       274     cycle mix        133
       275     cycle mix        117
       287     cycle mix        123
       288     uniform          116
       318     uniform          128
       319     charge           125
       408     charge           160
       409     charge           124
      1150     charge           420

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P699.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S699
    theorem leaves (w q lost h : Nat) (size : 2 <= w) (lo : 54 <= q)
        (small : w <= 5) (pair : 2*lost <= (w-1)*(w-2))
        (cover : 2*q <= h+2*lost+1) : 95 <= h := by
      have p := Nat.mul_le_mul (show w-1 <= 4 by omega) (show w-2 <= 3 by omega)
      omega
    theorem cycle (l h t P m : Nat) (size : 270 <= l+h)
        (outside : 4*l+9*h+t <= 10*P+9*m)
        (inside : 2*l <= 6*t+2*m) : 116 <= P+m := by omega
    theorem small (u h P m : Nat)
        (size : 115 <= u) (heavy : 114 <= h) (l : h < u)
        (simple : 4*u+6*h <= 10*(P+m))
        (one : u=115  ->  116 <= P+m)
        (two : u=116  ->  h=114  ->  4*u+6*h+4 <= 10*(P+m)) :
        116 <= P+m := by omega
    theorem tail (u w P m : Nat)
        (u0 : 319 <= u) (p : u <= 10*P+m)
        (cut : u <= 408  ->  w <= 8)
        (moment : 101 <= w  ->  6*101*40 <= 101*100+12*u)
        (q : 12*u <= 30*P+12*w+12*m) : 116 <= P+m := by omega
    theorem partition (u P m : Nat)
        (a : u <= 164  ->  116 <= P+m)
        (b : 165 <= u  ->  u <= 220  ->  4*u+6*105 <= 10*(P+m))
        (c : 221 <= u  ->  u <= 287  ->  4*u+5*95 <= 10*(P+m)  \/  116 <= P+m)
        (d : 288 <= u  ->  u <= 318  ->  4*u <= 10*(P+m))
        (e : 319 <= u  ->  116 <= P+m) : 116 <= P+m := by omega
    #print axioms leaves
    #print axioms cycle
    #print axioms small
    #print axioms tail
    #print axioms partition
    end S699

