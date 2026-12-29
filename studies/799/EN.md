# Minimum triple requirements in the absence of copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With no copies the positive odd branch requires at least 404 odd-weight triples. The even branch requires absolute triple mass at least 1486.

## V   Copy incidences and obstructions

Use A, F, C and J of Study 798 and initially allow arbitrary P. Positive odd support B reaches 1208 by Study 770. An odd table requires odd copy multiplicity or an odd correction. Thus

    30P+3F >= 1208+2J

If B vanishes, Study 797 gives thirty times P plus twice d at least 4458 plus m. The absolute charge then yields

    30P+3A >= 4458+2C

## Threshold structure at zero copies

At zero P, odd tables coincide with odd corrections entry by entry. In the positive branch F is even and at least 404. Equality puts m between 1208 and 1212 and J at most two. Asymmetric directions raise the minimum to 554 by Study 779. Vanishing directions with positive B raise it to 620 by Study 730.

For even tables with zero P, A reaches 1486. Equality forces zero C, exactly 2229 nonzero corrections and absolute value two for each. Absolute triple mass below 404 excludes both zero-copy branches since F cannot exceed A.

## Scope of verification

Lean checks the two residual bounds, rounding and necessary conditions at the thresholds.

At zero copies increase cancellation and compute even lower bounds for the odd count and absolute mass.

## Critical triple counts

At zero copies increase cancellation and compute even lower bounds for the odd count and absolute mass.

        loss       odd F    even A    asymmetric F    quiet F
           0         404      1486             554        620
           1         404      1488             554        620
           2         404      1488             556        622
           3         406      1488             556        622
           4         406      1490             556        622
           5         406      1490             558        624
           6         408      1490             558        624
           7         408      1492             558        624
           8         408      1492             560        626
           9         410      1492             560        626
          10         410      1494             560        626
          11         410      1494             562        628
          12         412      1494             562        628
          13         412      1496             562        628
          14         412      1496             564        630
          15         414      1496             564        630

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P799.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S799
    theorem odd (P B m J F : Nat) (p : 1208 <= B) (q : B <= 30*P+m)
        (r : 3*F=m+2*J) (e : F%2=0) :
        1208+2*J <= 30*P+3*F  /\ 
        (P=0  ->  404 <= F  /\  (F=404  ->  1208 <= m  /\  m <= 1212  /\  J <= 2)  
        /\ 
          (1660 <= B  ->  554 <= F)  /\  (1858 <= B  ->  620 <= F)) := by omega
    theorem even (P d m A C : Nat) (a : 4458+m <= 30*P+2*d)
        (b : 2*d+2*C <= 3*A+m) :
        4458+2*C <= 30*P+3*A  /\  (P=0  ->  1486 <= A)  /\ 
        (P=0  ->  m=0  ->  A=1486  ->  C=0  /\  d=2229) := by omega
    #print axioms odd
    #print axioms even
    end S799

