# Short fixed supports and their edge boundary

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With asymmetric directions both odd tables and odd corrections number at least 1624. A smaller cut side of at least sixty improves the estimate.

## III   Global bounds and odd corrections

For asymmetric D take the smaller side X of the nontrivial cut of Study 771 of size s. Its indicator is fixed by A, giving odd counts q into X internally and even counts outside. Study 647 gives s at least 58. Write I for the internal sum of q.

    s(s-58)=sum_in q(q-1)+sum_out q(q-2)

Subtract exterior contacts from the count of paths of length two. For odd internal q its product with its predecessor is at least three times q minus one taken together. Exterior terms are nonnegative.

    3(I-s) <= s(s-58)      cut=57s-I

## Joining to the spectral estimate

Use also the cut bound of Study 660. The smaller side is at most 1625. Comparing both estimates gives cut at least 3248 with strict increase above size 58. Each cut edge carries one direction, while an odd table or odd correction contributes at most two directions.

## Scope of verification

Lean checks the odd-contact moment bound and every possible smaller-side size.

Recompute the moment and spectral floors with integers, displaying sizes near their transition.

## Thresholds for the smaller side

Recompute the moment and spectral floors with integers, displaying sizes near their transition.

        s   moment     spectral    cut floor
       58      3248         2849         3248
       59      3285         2897         3285
       60      3320         2945         3320
       61      3355         2993         3355
       62      3390         3041         3390
       63      3423         3089         3423
       64      3456         3137         3456
       65      3489         3185         3489
       66      3520         3233         3520
       67      3551         3281         3551
       68      3582         3329         3582
       69      3611         3377         3611
       70      3640         3425         3640
       71      3669         3473         3669
       72      3696         3521         3696
       73      3723         3569         3723
      100      4200         4847         4847
     1625   -757791        40625        40625

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P772.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S772
    theorem internalMoment (q : Nat) (p : q%2=1) :
        3*(q-1) <= q*(q-1) := by
      by_cases h : 3 <= q
      * exact Nat.mul_le_mul_right _ h
      * rw [show q=1 by omega]; decide
    theorem scan : forall  i : Fin 1568, let s := i.val+58
        (3*3248+s*(s-58) <= 168*s  \/  3250*3248 <= 50*s*(3250-s))  /\ 
        (s=58  \/  3*3248+s*(s-58) < 168*s  \/  3250*3248 < 50*s*(3250-s)) := by
      decide +kernel
    #print axioms internalMoment
    #print axioms scan
    end S772

