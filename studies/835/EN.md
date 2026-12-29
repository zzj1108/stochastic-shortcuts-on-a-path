# Exterior projection and partner exclusion on a sixty-cut

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

On a sixty-cut with at most 1666 odd tables, every exterior point touching the first layer has no exterior odd partner.

## IV   Common covers and directed cuts

Use Study 834. Let Y be the exterior points of positive q and Z the remaining ones. Put s equal to B less half the cut. Reserve one odd incidence per cut edge, leaving twice s. At B at most 1666 only two cases remain

    (a,b)=(16,3)   s <= 2       (a,b)=(20,0)   s <= 6

On Y and Z charge w equal to odd degree plus direction outdegree less q. Each cut contact pays one baseline unit. Excess incidences count at most twice, so w is nonnegative with sum at most four times s. At Z the neighboring q sum is 60. By Studies 771 and 776 each nonzero AH row on Z needs at least 54 units of w in its closed neighborhood.

## Repetition and cancellation

In the first case each point repeats at most 58 times. In the second no fours occur. Each Z sees 30 Y points so contributes at most 28 times including itself. At Y the neighboring sum is 58. The two inside neighbors contribute at most six, leaving at least 26 Y neighbors and at most 29 Z neighbors. Thus the nonzero row caps are eight and twelve.

In both cases every Y sees at least 27 Z points since at q two or four there are at most 28 or 26 same-layer neighbors. An exterior odd partner p has odd degree at most twice s plus four in case one or plus two in case two, at most 14. Other partners cancel the p coordinate on at most 13 of those Z rows by uniqueness of a common neighbor. At least 14 nonzero rows would remain.

## Scope of verification

Lean checks the two defect cases, projection costs and conflicting witness counts.

List the relaxed bounds used in the proof. Column three ranges over excesses at even B.

## Worst projection count by defect parameters

List the relaxed bounds used in the proof. Column three ranges over excesses at even B.

      threes   fours        s    rows max    needed
          16       3        0           0        24
          16       3        2           8        20
          20       0        0           0        26
          20       0        2           4        22
          20       0        4           8        18
          20       0        6          12        14

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P835.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S835
    theorem rows (a b B s n : Nat) (p : B <= 1666)
        (q : 3*a+4*b=60) (r : B+a=1680+s)
        (t : 54*n <= 232*s) (v : b=0  ->  54*n <= 116*s) :
        ((a=16  /\  b=3  /\  s <= 2)  \/  (a=20  /\  b=0  /\  s <= 6))  /\  n <= 12
         := by omega
    theorem partner (s n k : Nat) (a : s <= 6) (b : n <= 12)
        (c : k <= 4+2*s) (f : 2 < s  ->  k <= 2+2*s) (d : 27+1 <= n+k) : False := 
        by omega
    #print axioms rows
    #print axioms partner
    end S835

