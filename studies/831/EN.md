# Covering odd edges using all vanishing projection rows

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Under symmetric directions and R at most 2588 the vertices of combined degree at least 64 cover both H and D. The injection now uses every zero row of AH.

## IV   Common covers and directed cuts

Let K denote the combined degree at a root. Since d is at most k, the zero-projection price in Study 821 reaches the smaller of twice K and 114. Indeed twice d is at most 56 when K is at most 56, and k reaches 29 for K at least 58. Nonzero rows always cost 114.

For K from 58 through 62 the 57 terms cost at least 6498. The budget 2910 of Study 830 plus 56K is at most 6382. Thus the D cover of Study 827 already has degrees at least 64.

## Two small endpoints cannot form an odd edge

Suppose both ends of an H edge have combined degree below 64. At the larger end x let K be its degree, at most 56. Let r count host neighbors of x with vanishing AH row. Each needs another contribution at the opposite coordinate. Two neighbors cannot use the same witness since that would give a quadrangle.

Thus r is at most the opposite odd degree less one and hence at most K less one. Maximize the number of cheaper rows in the summation of Study 822 to obtain

    R+T >= 114(58-K)+2K(K-1)-56K = 2914+2(K-43)^2

This contradicts 2910. Counting only zero V rows could miss cheaper rows where AH vanishes but V does not.

## Scope of verification

Lean checks a common price for the three row types, the quadratic estimate for low endpoints and the upper interval exclusion.

Minimize over all counts of zero projection rows at each even degree. The last column is excess over 2910.

## Total degree required by an uncovered edge

Minimize over all counts of zero projection rows at each even degree. The last column is excess over 2910.

        K   zero rows   min total   excess
        2           1        6276     3366
        4           3        5956     3046
        6           5        5652     2742
        8           7        5364     2454
       10           9        5092     2182
       12          11        4836     1926
       14          13        4596     1686
       16          15        4372     1462
       18          17        4164     1254
       20          19        3972     1062
       22          21        3796      886
       24          23        3636      726
       26          25        3492      582
       28          27        3364      454
       30          29        3252      342
       32          31        3156      246
       34          33        3076      166
       36          35        3012      102
       38          37        2964       54
       40          39        2932       22
       42          41        2916        6
       44          43        2916        6
       46          45        2932       22
       48          47        2964       54
       50          49        3012      102
       52          51        3076      166
       54          53        3156      246
       56          55        3252      342
       58           0        3250      340
       60           0        3138      228
       62           0        3026      116

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P831.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S831
    theorem zeroPrice (k d : Nat) (h : d <= k) :
        min (2*(k+d)) 114 <= 2*k+58 := by omega
    theorem low : forall  i j : Fin 57, let k := i.val
        let r := j.val
        r+1 <= k  ->  2914+56*k <= 114*(57-r)+2*k*r := by decide +kernel
    theorem high (k : Nat) (a : k <= 62) :
        2910+56*k < 57*114 := by omega
    #print axioms zeroPrice
    #print axioms low
    #print axioms high
    end S831

