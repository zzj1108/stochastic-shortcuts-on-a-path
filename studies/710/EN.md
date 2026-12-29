# A direct exclusion interval from small covers

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57, a positive odd-table count at most 854 requires every cover to have at least 30 vertices. Without a cover hypothesis the positive count is at least 842.

## I   Rectangular annihilation and small covers

Suppose the odd-table graph H has B edges with B positive and at most 854. Directions D are symmetric. From any cover of at most 29 vertices remove redundancies to get W. Size 29 costs at least 856 by Study 707, leaving smaller sizes.

If D vanishes outside the cover, common-cover rigidity in Study 665 forces H empty. Thus a direction edge survives outside. For size at most 27 the two-layer tree and exterior rows of Study 694 already require 870 odd tables.

## The remaining size

At cover size 28 the minimum positive exterior degree d is at most 27. Study 694 bounds total degree below by the first expression. Study 709 bounds that same degree above by the second.

    29(30-d)+(1+d^2)d >= 813
    31(B-840) <= 434

This excludes small covers. Now if B is at most 840 then four times 840 lies below 58 squared. Study 704 gives a cover of at most 28. Parity of B gives the floor 842. No existence in the interval from 842 to 854 is asserted.

## Scope of verification

Lean checks three cover ranges, half-distance rounding and the total parity step.

Recompute all minimum degrees by the unrounded Study 694 formula with 854 as the crossing budget cap.

## Opposing demands on a 28-point cover

Recompute all minimum degrees by the unrounded Study 694 formula with 854 as the crossing budget cap.

     d    core    exterior   need    available
     1       2         841    843          434
     2      10         812    822          434
     3      30         783    813          434
     4      68         754    822          434
     5     130         725    855          434
     6     222         696    918          434
     7     350         667   1017          434
     8     520         638   1158          434
     9     738         609   1347          434
    10    1010         580   1590          434
    11    1342         551   1893          434
    12    1740         522   2262          434
    13    2210         493   2703          434
    14    2758         464   3222          434
    15    3390         435   3825          434
    16    4112         406   4518          434
    17    4930         377   5307          434
    18    5850         348   6198          434
    19    6878         319   7197          434
    20    8020         290   8310          434
    21    9282         261   9543          434
    22   10670         232  10902          434
    23   12190         203  12393          434
    24   13848         174  14022          434
    25   15650         145  15795          434
    26   17602         116  17718          434
    27   19710          87  19797          434

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P710.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S710
    theorem floorCost : forall  i : Fin 28, 0 < i.val  -> 
        813 <= 29*(30-i.val)+(1+i.val^2)*i.val := by decide +kernel
    theorem exclude (w B : Nat) (pos : 0 < B) (size : w <= 29)
        (a : w <= 27  ->  870 <= B)
        (b : w=28  ->  exists  d, 0 < d  /\  d <= 27  /\ 
          29*(30-d)+(1+d^2)*d <= 31*(B-840))
        (c : w=29  ->  856 <= B) : 855 <= B := by
      by_cases x : w=28
      * obtain <d,i,j,q> := b x
        have f : 813 <= 29*(30-d)+(1+d^2)*d := floorCost <d,by omega> i
        omega
      * omega
    theorem lower (B : Nat) (q : B%2=0) (p : 0 < B)
        (h : B <= 840  ->  exists  w, w <= 29  /\  855 <= B) : 842 <= B := by omega
    #print axioms floorCost
    #print axioms exclude
    #print axioms lower
    end S710

