# Long cuts and local excess on sixty vertices

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

An asymmetric cut with smaller side at least 62 has at least 3390 edges. At size sixty each interior point sees exactly one point exceeding its baseline.

## IV   Common covers and directed cuts

Studies 771 and 772 give a smaller cut side X fixed by adjacency over the binary field. Its size u is even from 58 to 1625. Write Q for cut size. Two-step counting and spectral mixing give

    3Q+u^2 >= 226u         65Q+u^2 >= 3250u

Comparing the two tests gives 3390 from size 62 onward. Now take size 60 and let q be degree into X. Use baseline one inside and two outside, using the latter only at contacts with X.

## Excess at each interior point

At x in X the sum of q over its neighborhood is 116 less q(x) by the Moore identity. The baselines sum to 114 less q(x). The excess is two and each summand is nonnegative and even. Precisely one is two. Every point of positive q occurs in such a neighborhood.

Thus inside degrees are one or three and outside degrees zero, two or four. For a threes and b fours their neighborhoods partition X. No matching of the threes is assumed.

    3a+4b=60             Q=3360-2a

## Scope of verification

Lean checks the splice of the two cut bounds and the aggregate excess equations.

List the cut size and its floor for either table count by numbers of internal threes and external fours.

## Defect distributions on sixty vertices

List the cut size and its floor for either table count by numbers of internal threes and external fours.

      inside 3    outside 4    cut    half
             0           15   3360    1680
             4           12   3352    1676
             8            9   3344    1672
            12            6   3336    1668
            16            3   3328    1664
            20            0   3320    1660

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P834.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S834
    theorem large : forall  i : Fin 1626, let u := i.val
        62 <= u  ->  3*3389+u*u < 226*u  \/  65*3389+u*u < 3250*u := by decide 
        +kernel
    theorem partitionCounts (a b Q I : Nat) (x : 3*a+4*b=60)
        (y : I=60+2*a) (z : Q+I=57*60) :
        a%4=0  /\  3320 <= Q  /\  Q+2*a=3360 := by omega
    #print axioms large
    #print axioms partitionCounts
    end S834

