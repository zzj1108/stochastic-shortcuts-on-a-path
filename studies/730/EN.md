# The 1858 bound with zero directions and exclusion of short support

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A nonempty odd-table graph with zero directions has at least 1858 edges. With at most four odd corrections this also applies whenever there are odd tables.

## III   Supports and weights with zero directions

Let U be the active set. We partition by its size u. Below 260 the partner forest forces 101 heavy vertices or every column is heavy. Study 729 gives 2842.

In the middle, light partners have high internal degree and Study 721 limits covers. Study 728 requires twice the count at least 3714 and parity gives 1858. From 760 the supply certificate of Study 726 gives 1860.

    D=0, B>0   ==>   B >= 1858

If odd corrections m number at most four, Study 660 gives even symmetric directions with at most four edges. No cycle fits, so directions vanish. Throughout the zero-direction case combine Study 699 to obtain

    30P+m >= 1858       P+m >= 116

At P zero with positive odd support, vanishing directions require at least 1858 odd corrections. At m zero the endpoint bound still gives the stronger 116 copies. Adding the budgets would charge the same copies twice.

## Scope of verification

Lean checks interval assembly and separate constraints on odd corrections and copy multiplicities.

For each m compare table counting with the endpoint cost of Study 699, assuming vanishing directions.

## Combining with copy costs

For each m compare table counting with the endpoint cost of Study 699, assuming vanishing directions.

       m      tables   endpoint    combined
       0          62        116         116
       2          62        114         114
       4          62        112         112
       6          62        110         110
      10          62        106         106
      20          62         96          96
      30          61         86          86
      40          61         76          76
      50          61         66          66
      54          61         62          62
      55          61         61          61
      56          61         60          61
      57          61         59          61
      58          60         58          60
      59          60         57          60
      60          60         56          60
      70          60         46          60
      80          60         36          60
     100          59         16          59
     200          56          0          56
     400          49          0          49
     800          36          0          36
    1000          29          0          29
    1500          12          0          12
    1856           1          0           1
    1858           0          0           0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P730.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S730
    theorem assembly (u B : Nat)
        (a : u < 260  ->  2842 <= B)
        (b : 260 <= u  ->  u < 760  ->  3714 <= 2*B)
        (c : 760 <= u  ->  1860 <= B) (p : B%2=0) : 1858 <= B := by omega
    theorem count (P m B : Nat) (x : 1858 <= B) (y : B <= 30*P+m)
        (z : 116 <= P+m) :
        (P=0  ->  1858 <= m)  /\  (m <= 4  ->  112 <= P)  /\ 
        (m <= 57  ->  61 <= P) := by omega
    #print axioms assembly
    #print axioms count
    end S730

