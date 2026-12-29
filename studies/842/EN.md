# Unified charges for supports from 165 through 259

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions, supports from 165 to 259 force P plus m at least 142. The weight gap changes just after 220.

## V   Copy bounds and zero-copy tests

Set N equal to copy count P plus odd correction count m. Charge each active point free of odd corrections by the necessary number of copies. The other points number at most m, each allowing ten reserved units. By Studies 679 and 699 a two or four requires four units since up to three copies leave at least six remote points. Weight 56 or more costs ten.

From 165 to 220 Study 696 permits only twos as light points. All others reach 56. Let l count lights and w partners. Five neighborhoods of size 56 require 270 positions, so w is at most four. Without lights simply charge ten.

    w=2     114+2l <= u         w=3     l+328 <= 2u
    w=4     u >= 218            u-l >= 105

The first two bounds are Studies 819 and 841. Four partner neighborhoods use at least 224 less six. By Study 699 each of two low-degree partners in the forest sees at most three lights, giving at least 105 heavy points.

## After fours appear

From 221 through 259 count fours as light too. The forest estimate in Study 729 gives at least 101 heavy points. In every case ten times u less six times l exceeds 1410.

## Scope of verification

Lean derives one integer floor for the forest and shared-partner cases.

Minimize the charge over each support and partner case, without requiring feasible incidence ratios.

## Minimum cost by support type

Minimize the charge over each support and partner case, without requiring feasible incidence ratios.

       type    first    last   cheapest u    cost
       none      165     220          165    1650
        two      165     220          165    1500
      three      165     220          220    1528
       four      218     220          218    1502
       late      221     259          221    1490

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P842.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S842
    theorem medium (u l N : Nat) (p : 165 <= u) (q : u <= 259)
        (r : 10*u <= 10*N+6*l)
        (a : u <= 220  ->  l=0  \/  114+2*l <= u  \/  l+328 <= 2*u  \/ 
          (218 <= u  /\  l+105 <= u))
        (b : 221 <= u  ->  l+101 <= u) : 142 <= N := by omega
    #print axioms medium
    end S842

