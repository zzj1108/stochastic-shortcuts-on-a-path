# Twelve outliers and a cover of size 604

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch the joint cover in Study 734 contains at least 604 vertices for every threshold from two to 56.

## IV   Spectral constraints on even tables

Let r be departure degree, q the host degree into the set S of departure endpoints, C the vertices with q at least 57 less k and a the degree into C. Form Y by adjoining to C the vertices with r above k or with q plus a plus r at least 57.

By Study 734 both orientations of the reference path give coverage of all departure nonedges. By Study 685 edge ratios agree on each remaining component. Deleting at most 603 would leave at least 2647 vertices.

## Cuts without edges

If components split into two groups of at least 13 each, trim to 2647 in total, with smaller side a and other side b. Twice the host matrix plus identity has eigenvalue 115 on constants and norm 15 on their complement. Centering the indicators of the two disjoint nonadjacent groups yields

    13225 ab <= 225(3250-a)(3250-b)

At fixed sum the difference increases with the product and already equals 4202250 at 13. If the largest component had fewer than 13 vertices, accumulate components to reach 13 for the first time, stopping at most at 24. Thus at most twelve vertices lie outside the giant component.

Subtract the common ratio on the largest component times G. All entries within that component vanish. Its complement of size at most 615 covers the support, contradicting Study 788.

## Scope of verification

Lean checks mixing on the cut interval, accumulated block sizes and the final cover budget.

Vary the deletion size and enumerate the largest smaller side allowed by mixing.

## Threshold for an empty cut

Vary the deletion size and enumerate the largest smaller side allowed by mixing.

      removed    outside cap    cover cap    gap at 13
          597             12          609      9603750
          598             12          610      8703500
          599             12          611      7803250
          600             12          612      6903000
          601             12          613      6002750
          602             12          614      5102500
          603             12          615      4202250
          604             12          616      3302000
          605             12          617      2401750
          606             12          618      1501500
          607             12          619       601250
          608             13          621      -299000
          609             13          622     -1199250

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P789.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S789
    theorem cuts : forall  i : Fin 1324, 13 <= i.val  -> 
        let a := i.val
        let b := 2647-a
        225*((3250-a)*(3250-b)) < 13225*(a*b) := by decide +kernel
    theorem prefixSize (a b : Nat) (p : a < 13) (q : b < 13)
        (h : 13 <= a+b) : 13 <= a+b  /\  a+b <= 24  /\  13 <= 2647-(a+b) := by 
        omega
    theorem cover (y z : Nat) (p : y <= 603  ->  z <= 12)
        (q : 616 <= y+z) : 604 <= y := by omega
    #print axioms cuts
    #print axioms prefixSize
    #print axioms cover
    end S789

