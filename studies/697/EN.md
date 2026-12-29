# Exterior centres and a copy bound for heavy columns

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Assume the odd-table graph H is nonempty and its direction matrix vanishes. If all active columns weigh at least 58 then Petersen count P plus odd correction count m is at least 116. We also treat support size 115 with one light column. The key is to charge common neighbours outside the support.

## 1   Double contact outside cannot carry an odd table

Let H have B edges and active set U of size u. At a host vertex v write q(v) for its number of U neighbours. Assign each H edge to its unique common neighbour. Let h count assignments outside U. Zero directions force even degrees for H restricted to any neighbourhood, so a centre with q equal to two receives no edge.

An exterior vertex cannot have exactly one U neighbour, since its AH row would equal a nonzero H row, contrary to the support in Study 656. Exterior load is thus bounded by q times q minus two in parentheses. For q at least three this dominates all unordered pairs.

## 2   Deducting first incidences outside

Let I and O sum q times its predecessor inside and outside respectively, and Q sum exterior q. Distinct vertices in U have no common neighbour if adjacent and one otherwise. Total incidence is 57u, giving

    I+O+58u = u^2+Q       2(B-h) <= I       h+Q <= O
    2B+58u <= u^2+h

The final h must be kept. A triple contact can carry three edges, and after first incidences only one unordered count is paid for.

## 3   Additional copy costs at centres

At most m active vertices touch an odd correction since that graph has even degrees and m edges. Elsewhere the H column equals copy parity. Weight at least 58 requires ten copy incidences. Except for at most m assignments, an exterior assigned pair occurs in a copy, which also contains its common neighbour and supplies at most three pairs there.

    30(P+m)+m >= 30u+h      h >= 116u-u^2

Exterior centre incidences and internal endpoint incidences are disjoint. Studies 648 and 656 give u at least 102. If P plus m were at most 115, then u is at most 118 and already the internal price rules out u at least 116. For 102 through 115, B lies between 29u and 30P plus m, giving m at most 16. The exterior term eliminates every remaining value.

## 4   One light column at the boundary

At u equal to 115 with one column of weight two and 114 of weight at least 58, total degree is at least 6614, so h is at least 59. A weight-two column untouched by odd correction requires at least four copies by Study 650. Hence

    3432+h <= 30(P+m)+m      3307 <= B <= 30P+m

At P plus m at most 115 the latter bound forces m at most four, contradicting the first. Lean checks local capacity, elimination and both endpoint cases. The assignments and intersection facts use this text and the cited studies.

## Capacity at an exterior centre

Double contact excludes marked pairs. Triple contact can saturate the cost.

       q   max h      cost   slack
       0       0         0       0
       2       0         0       0
       3       3         3       0
       4       6         8       2
       5      10        15       5
       6      15        24       9
       7      21        35      14
       8      28        48      20
       9      36        63      27
      10      45        80      35
      11      55        99      44
      12      66       120      54
      13      78       143      65
      14      91       168      77
      15     105       195      90
      16     120       224     104
      17     136       255     119
      57    1596      3135    1539

## Terminal slack for heavy columns

Assuming at most 115 copies plus odd corrections, bound m by table count before charging exterior centres.

       u   min B    min h    max m      slack
     102    2958     1428       16       1022
     103    2987     1339       15        964
     104    3016     1248       14        904
     105    3045     1155       13        842
     106    3074     1060       12        778
     107    3103      963       11        712
     108    3132      864       10        644
     109    3161      763        9        574
     110    3190      660        8        502
     111    3219      555        7        428
     112    3248      448        6        352
     113    3277      339        5        274
     114    3306      228        4        194
     115    3335      115        3        112

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P697.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S697
    theorem external (q h : Nat) (two : 2*h+q <= q*q)
        (small : q <= 2  ->  h=0) (touch : q != 1) :
        h+2*q <= q*q := by
      by_cases b : q <= 2
      * have a := small b
        have c : q=0  \/  q=2 := by omega
        rcases c with c|c <;> subst q <;> omega
      * have x := Nat.mul_le_mul_left q (show 3 <= q by omega)
        rw [Nat.mul_comm q 3] at x
        omega
    theorem capacity (u B h i o q : Nat)
        (inside : 2*B <= i+2*h) (outside : h+q <= o)
        (pairs : i+o+58*u = u*u+q) :
        2*B+58*u <= u*u+h := by omega
    theorem scan : forall  u : Fin 116, 102 <= u.val  -> 
        u.val*u.val+3450+20 < 146*u.val := by decide +kernel
    theorem dense (u B h P m : Nat) (lo : 102 <= u) (inner : u <= P+m) (rows : B <=
         30*P+m)
        (deg : 58*u <= 2*B) (pos : 2*B+58*u <= u*u+h)
        (paid : 30*u+h <= 30*(P+m)+m) : 116 <= P+m := by
      by_cases b : u < 116
      * have a : u*u+3450+20 < 146*u := scan <u,b> lo
        omega
      * omega
    theorem oneLight (B h P m : Nat) (deg : 6614 <= 2*B)
        (pos : 2*B+58*115 <= 115*115+h)
        (paid : 3432+h <= 30*(P+m)+m)
        (rows : B <= 30*P+m) : 116 <= P+m := by omega
    #print axioms external
    #print axioms capacity
    #print axioms scan
    #print axioms dense
    #print axioms oneLight
    end S697

