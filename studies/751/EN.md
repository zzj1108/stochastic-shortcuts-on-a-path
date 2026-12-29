# Transport parity and the two projections of the odd-table matrix

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Directed transport data yield a binary matrix V with equal opposite projections and unchanged edge readings, placing odd tables and directions in one equation.

## I   Transport parity and local cancellation

Assume a simple graph X with parameters (3250,57,0,1) and adjacency A. Every nonedge has a unique centre. Studies 615 and 621 reduce its 3080 separated transports to permutations of 54 symbols. Let e count even permutations and T all transpositions in the cycle decompositions. For the induced Petersen multiplicity p of that pair,

    p+T=1540       delta=T-e       H(x,y)=e mod 2

H vanishes on host edges and the diagonal. Work over the binary field. Restrict AH to host edges to obtain D and write F for identity plus A. Here and in subsequent local estimates assume symmetric D. Studies 651 and 655 give zero row sums of H and D and

    H+AH+HA=FDF          AF=FA=J

## One-sided correction retaining directions

Put V equal to H plus FD. Vanishing column sums give zero AFD. The displayed equation yields

    AV=AH=VF             H=V+FD

Conversely column parity and the definition of V turn the projection equality back into the original equation. V need not be symmetric. On host edges AD vanishes by triangle exclusion and its diagonal is zero by even direction degrees. Thus V reads D on edges and vanishes on the diagonal.

## Testable necessary conditions

At zero copies H is exactly the odd correction graph. Every candidate with symmetric directions must therefore pass this test. Transport realisability remains a separate requirement.

## Scope of verification

Lean verifies conversion and recovery at a coordinate. The input identities on graphs come from the earlier proofs.

Use pentagons for D and algebraic input FDF for H on two small models. Check projection conversion and edge readings of FD without requiring transport data.

## Independent binary matrix test

Use pentagons for D and algebraic input FDF for H on two small models. Check projection conversion and edge readings of FD without requiring transport data.

     degree    cycle size     nonzero V     common image
          3           5            50              0
          3           5            50              0
          3           5            50              0
          3           5            50              0
          3           5            50              0
          3           5            50              0
          7           5           410              0
          7           5           410              0
          7           5           410              0
          7           5           410              0
          7           5           410              0
          7           5           410              0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P751.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S751
    theorem project (h a b f j : Bool) (z : j=false) :
        ((h ^^ a ^^ b)=f)  iff  ((a ^^ j)=(h ^^ b ^^ f)) := by
      subst j
      cases h <;> cases a <;> cases b <;> cases f <;> decide
    theorem inverse (h t : Bool) : (h ^^ t ^^ t)=h := by
      cases h <;> cases t <;> decide
    #print axioms project
    #print axioms inverse
    end S751

