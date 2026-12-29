# Piecewise asymmetric bounds and a zero-copy test

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With asymmetric directions at least 1668 tables are odd. If the copy count is zero at least 556 triples have odd weight. Both thresholds refine by smaller cut size.

## IV   Common covers and directed cuts

Let u be the smaller side size of the asymmetric cut of Study 771. It is even and at least 58, giving three cases. Each cut direction uses an odd-table incidence and an odd-correction incidence. These tables need not coincide.

    u=58       B >= 1712    m >= 1624
    u=60       B >= 1668    m >= 1660
    u>=62      B >= 1696    m >= 1695

The first two B bounds are from Studies 839 and 836. The last uses Study 834 and even B. Only cut length is used for m. In particular below 1696 odd tables, an asymmetric case could only come from a sixty-cut.

## When copies are absent

Study 798 gives three times the odd-weight count F at least m with F even. If P vanishes then m equals B by the table identity of Study 800. Hence the three floors for F are 572, 556 and 566. The two-sided annihilation of H is not assumed for general odd corrections.

## Scope of verification

Lean merges cut sizes and bounds on odd tables and corrections, then rounds by weight parity.

Divide the table floor by three and round up to even. The long-cut row uses even B as well.

## Triple floors by branch

Divide the table floor by three and round up to even. The long-cut row uses even B as well.

       side      B       m   F general   F if P=0
         58   1712    1624         542         572
         60   1668    1660         554         556
        62+   1696    1695         566         566

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P840.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S840
    theorem casesBound (u B m F : Nat) (p : 58 <= u) (e : u%2=0) (b : B%2=0)
        (x : u=58  ->  1712 <= B  /\  1624 <= m)
        (y : u=60  ->  1668 <= B  /\  1660 <= m)
        (z : 62 <= u  ->  3390 <= 2*B  /\  3390 <= 2*m)
        (q : m <= 3*F) (r : F%2=0) :
        1668 <= B  /\  1624 <= m  /\  (B < 1696  ->  u=60)  /\ 
        (m=B  ->  556 <= F  /\  (u=58  ->  572 <= F)  /\  (62 <= u  ->  566 <= F)) 
        := by omega
    #print axioms casesBound
    end S840

