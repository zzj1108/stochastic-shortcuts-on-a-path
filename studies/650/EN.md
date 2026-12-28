# Charging individual copies and a uniform lower bound under swap balance

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a simple graph of parameters (3250,57,0,1), suppose separated transposition totals and even counts agree modulo two on every table and some nonedge has odd Petersen multiplicity. Then there are at least 102 copies. Exact equality on every table gives at least 98 copies regardless of multiplicity parity. A charge on each copy covers the large-support regime.

## 1   Quantities to control

P counts unlabelled induced Petersen copies and t(x) counts copies at x. Write Z for nonedge multiplicities modulo two, U for the active rows, u for their number and k(x) for the row weight. First assume nonzero Z and per-table parity agreement. Study 649 treats u through 259. We take u at least 260.

Study 647 shows that each point of an active row support B has at least 58 minus k neighbors in U. It also gives the following weight restrictions.

    k <= 6t        1 + k(58-k) <= u

If t is at most three, the intersection bound of two remote points gives k from six to eighteen. Thus for u through 312 every active point costs at least four and ten times P is at least 1040.

## 2   Surviving remote points in each copy

Let W be the union of Z row supports at active vertices with t at most three, and w its size. Each member has degree at least 40 into U. Fix an active x in a copy C. Each of the other t minus one copies can remove at most two of the six remote vertices in C. A removal needs at least one overlap, without requiring exactly one.

    surviving in C >= 6 - 2(t-1)

A vertex of multiplicity one, two or three forces at least six, four or two members of W respectively inside C. These floors hold separately for every copy containing the vertex. An average across its copies would be insufficient.

## 3   Capacity of one copy

Price just the vertices of U outside W. Divide twelve units per vertex equally among its t copies. For a fixed C let a,b,c,d count priced vertices of multiplicity one, two, three and at least four. The load is at most

    12a + 6b + 4c + 3d

If a is positive at most four positions can be priced. Two priced singletons must be adjacent, since otherwise one would be an odd remote point of the other and belong to W. Triangle exclusion gives a at most two. The load is at most twice twelve plus twice six, or 36.

If a vanishes but b is positive, at most six points pay six. If both vanish and c is positive, at most eight points pay four. With only the fourth class the limit is 30. Summing gives

    12(u-w) <= 36 P

## 4   Bounding W

Suppose P is at most 101, so u is at most 1010. For u from 313 through 374 each even k from 8 to 18 violates Section 1. Rows generating W must weigh six, giving internal degree at least 52. Eight such vertices have neighborhood union at least eight times 52 minus 28, or 388. Thus w is at most seven.

For the remaining range suppose 70 members of W are chosen. Sum their neighborhood multiplicities m over U to obtain at least 2800. The ordered second factorial moment is at most 70 times 69. The integer tangent for m then gives

    4m <= m(m-1)+6
    11200 <= 70(69) + 6(1010) = 10890

This contradiction gives w at most 69. The two ranges give u minus w at least 313 minus seven or 375 minus 69, both 306. The charge gives P at least 102, contradicting the supposition.

## 5   Combination and logical boundary

With an odd nonedge, this argument and Study 649 require only per-table parity agreement. In the absence of odd nonedges, applying Study 646 requires the stronger numerical equality of the two counts. Taking the smaller bound gives 98 under exact table balance.

Conversely, below 98 copies at least one table fails exact balance. With an odd nonedge and fewer than 102 copies some difference must be odd. The vanishing of such differences has not been proved.

## 6   Verification scope

Lean verifies the four load classes, integer tangent, packing bounds and case split. The program checks 133 admissible capacity patterns and 751 support sizes. Remote overlap, direction arguments and moment counts are proved here and in the cited studies.

## Load on a single copy

Necessary patterns only. Unpriced slots can be left unused.

    load   tuples    slack
       0        1       36
       3        1       33
       4        1       32
       6        2       30
       7        1       29
       8        1       28
       9        2       27
      10        2       26
      11        1       25
      12        5       24
      13        2       23
      14        2       22
      15        5       21
      16        5       20
      17        2       19
      18        8       18
      19        5       17
      20        5       16
      21        8       15
      22        8       14
      23        5       13
      24       12       12
      25        6       11
      26        6       10
      27        8        9
      28        7        8
      29        2        7
      30        8        6
      31        3        5
      32        3        4
      33        2        3
      34        2        2
      36        2        0

## Internal neighborhood capacity

Test at the endpoint 1010. Positive gaps certify impossibility.

      n    edges    k     excess
      1       40    0          0
      4      160    0        -12
      7      280    0        -42
     10      400    0        -90
     13      520    0       -156
     16      640    0       -240
     19      760    0       -342
     22      880    0       -462
     25     1000    0       -600
     28     1120    1       -536
     31     1240    1       -470
     34     1360    1       -422
     37     1480    1       -392
     40     1600    1       -380
     43     1720    1       -386
     46     1840    1       -410
     49     1960    1       -452
     52     2080    2       -392
     55     2200    2       -230
     58     2320    2        -86
     61     2440    2         40
     64     2560    2        148
     67     2680    2        238
     70     2800    2        310

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P650.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S650
    theorem load (a b c d w : Nat) (slots : a+b+c+d+w <= 10)
        (one : a > 0  ->  w >= 6  /\  a <= 2)
        (two : b > 0  ->  w >= 4)
        (three : c > 0  ->  w >= 2) :
        12*a + 6*b + 4*c + 3*d <= 36 := by
      by_cases h : a > 0
      * obtain <x,y> := one h
        omega
      by_cases j : b > 0
      * have := two j
        omega
      by_cases f : c > 0
      * have := three f
        omega
      omega
     
    theorem remote (t lost k : Nat) (a : 0 < t)
        (b : lost <= 2*(t-1)) (c : 6 <= k+lost) :
        8 <= k+2*t := by omega
     
    theorem tangent (z : Nat) (h : z <= 70) :
        4*z <= z*(z-1)+6 := by
      have p : forall  i : Fin 71, 4*i.val <= i.val*(i.val-1)+6 := by decide 
        +kernel
      exact p <z, by omega>
     
    theorem packing (u l : Nat) (h : u <= 1010)
        (j : 70*40 <= l) (k : 4*l <= 70*69+6*u) : False := by omega
     
    theorem shortPack (u : Nat) (h : u <= 374)
        (a : 8*52 <= u+28) : False := by omega
     
    theorem small : forall  i : Fin 6, 400 <=
        (2*i.val+8)*(58-(2*i.val+8)) := by decide +kernel
     
    theorem endgame (p u w : Nat) (h : 260 <= u)
        (tot : u <= 10*p) (lim : u <= 312  ->  4*u <= 10*p)
        (budget : 12*(u-w) <= 36*p) (a : 313 <= u  ->  u <= 374  ->  w <= 7)
        (b : u <= 1010  ->  w <= 69) : 102 <= p := by omega
    #print axioms load
    #print axioms remote
    #print axioms tangent
    #print axioms packing
    #print axioms shortPack
    #print axioms small
    #print axioms endgame
    end S650

