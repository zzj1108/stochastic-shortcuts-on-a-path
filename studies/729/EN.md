# Two low-degree forest vertices force dense short supports

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions, nonempty support below 260 forces at least 2842 odd tables. We count odd-table incidences directly without requiring zero corrections.

## III   Supports and weights with zero directions

Studies 648 and 656 give u at least 102. Below 115 every degree reaches 58 by Study 696 and the sum reaches 5916. Through 220 only weight two lies below 56. Up to 259 allow two or four, with the others still at least 56 since 54 times five plus one equals 271.

Let W unite partners of light columns. If there is a light column this set has at least two points with each q at least 54. Five would cover at least 260 neighbours. Thus W has size at most four and girth five makes it a forest. Pick two vertices of degree at most one there.

By Study 699 each selected vertex has at most three light neighbours. Each names a distinct pair among at most three other W positions. Deducting one overlap and six light neighbours leaves at least 101 heavy vertices.

    2B >= 56(101)+2(u-101) >= 5684

With no light columns simply charge 56 throughout. Every short interval thus gives at least 2842.

## Scope of verification

Lean checks the two-neighbourhood deductions and the interval budgets.

Start with a light-column allowance, pay the heavy supplement and retain the worst inputs.

## Minimum incidences by short interval

Start with a light-column allowance, pay the heavy supplement and retain the worst inputs.

       u    heavy count    total floor     even B
     102            102           5916      2958
     110            110           6380      3190
     114            114           6612      3306
     115            101           5684      2842
     120            101           5694      2848
     140            101           5734      2868
     160            101           5774      2888
     180            101           5814      2908
     200            101           5854      2928
     220            101           5894      2948
     221            101           5896      2948
     230            101           5914      2958
     240            101           5934      2968
     250            101           5954      2978
     259            101           5972      2986

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P729.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S729
    theorem tree (q lost h : Nat) (p : 54 <= q) (r : lost <= 3)
        (b : 2*q <= h+2*lost+1) : 101 <= h := by omega
    theorem short (u h B : Nat) (lo : 102 <= u)
        (a : u < 115  ->  58*u <= 2*B)
        (b : 115 <= u  ->  101 <= h  /\  54*h+2*u <= 2*B) :
        2842 <= B := by omega
    #print axioms tree
    #print axioms short
    end S729

