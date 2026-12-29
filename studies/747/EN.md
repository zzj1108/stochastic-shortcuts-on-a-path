# Two high-contact partners and a bound of 126 on short supports

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions, positive odd support and fewer than 165 active vertices, copies plus odd corrections total at least 126.

## V   Corrections and Petersen counts

Suppose P plus m is at most 125. Support size u is at least 102 by Studies 648 and 656. By Study 696 each active column weighs two or at least 58. Clean columns avoid odd corrections. Clean heavy columns need ten incidences. Clean light ones need four since with one to three copies unique remote points total at least six by Study 699.

For l light columns use reserve A equal to ten times u less six times l in Study 746. Twice B is at least 58u less 56l. Thus

    680u+9024g <= 3u^2+37500+17m+460l

With all columns heavy u is at most 125. Since B is at most thirty times P plus m, 29 times the sum of m and u is at most 3750. The chord bounds u squared by 227u less 12750, yielding a contradiction.

## When a weight-two column occurs

By Study 699 both partners have at least 56 active neighbours and three partners would cover at least 165. Thus there are only two. Every light point meets their unique common neighbour. The 56 other neighbours on each side are all active and cannot be light. Neither partner can be light.

    g >= 2       l+114 <= u       10u-6l <= 1250

Thus u is at most 141. Even allowing m equal to 125 and bounding the square by 141u contradicts the aggregate inequality.

## Scope of verification

Lean verifies quadratic elimination for heavy columns and the counting contradiction for two partners.

Raise odd corrections and light counts to their individual caps and record remaining deficits by size.

## Most permissive capacities under the contrary assumption

Raise odd corrections and light counts to their individual caps and record remaining deficits by size.

       u    light cap    odd cap       deficit
     102            0         27           189
     103            0         26           271
     104            0         25           347
     105            0         24           417
     106            0         23           481
     107            0         22           539
     108            0         21           591
     109            0         20           637
     110            0         19           677
     111            0         18           711
     112            0         17           739
     113            0         16           761
     114            0         15           777
     115            0         14           787
     115            1        125         16488
     116            0         13           791
     116            2        125         16015
     117            0         12           789
     117            3        125         15536
     118            0         11           781
     118            4        125         15051
     119            0         10           767
     119            5        125         14560
     120            0          9           747
     120            6        125         14063
     121            0          8           721
     121            7        125         13560
     122            0          7           689
     122            8        125         13051
     123            0          6           651
     123            9        125         12536
     124            0          5           607
     124           10        125         12015
     125            0          4           557
     125           11        125         11488
     126           12        125         10955
     127           13        125         10416
     128           14        125          9871
     129           15        125          9320
     130           16        125          8763
     131           17        125          8200
     132           18        125          7631
     133           19        125          7056
     134           20        125          6475
     135           21        125          5888
     136           22        125          5295
     137           23        125          4696
     138           24        125          4091
     139           25        125          3480
     140           26        125          2863
     141           27        125          2240

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P747.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S747
    theorem endgame (u l g m : Nat) (lo : 102 <= u) (cost : 10*u <= 1250+6*l)
        (cap : 680*u+9024*g <= 3*(u*u)+37500+17*m+460*l)
        (q : 29*u+29*m <= 3750+28*l)
        (a : 0 < l  ->  2 <= g  /\  l+114 <= u) : False := by
      by_cases t : 0 < l
      * obtain <_,_> := a t
        have h := Nat.mul_le_mul_left u (show u <= 141 by omega)
        omega
      * have h := Nat.mul_le_mul_right (u-102) (show u <= 125 by omega)
        rw [Nat.mul_sub, Nat.mul_sub] at h
        omega
    #print axioms endgame
    end S747

