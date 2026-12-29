# Four apices and an exact extension count

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For an explicit twelve-edge residual graph and fixed internal faces there are exactly 3024 to the fourth power shortest completions. Four distinct apices are attainable.

## I   Triple representations of one Petersen copy

Use labels zero through four. Stars zero and one both leave three edges centered at 01. Each other star i pairs i0 with i1 and pairs its remaining two vertices. Study 806 realizes these choices.

Let ijk denote the triangle on vertices ij, ik and jk. The residual graph consists exactly of the four edge-disjoint triangles below. The first three meet only at 01 and the last is separate.

    012     013     014     234

At least two vertices of each triangle have degree two, forcing a common color on its edges. The four choices are independent and repetitions are allowed.

## Counting eligible colors

All three pairs of a triangle share one centre. Its apex must avoid the exterior neighborhoods of exactly these four vertices. The 3240 exterior vertices lose four disjoint sets of 54, leaving 3024 choices per triangle. Multiply the four counts with the copy and internal faces fixed and without quotienting by automorphisms.

## Scope of verification

Lean checks color capacity and a partition by number of colors. The program verifies the triangles and apex classes.

Count assignments from the 2700 universal choices by set partitions. The full count also permits vertices touching part of the copy.

## Assignments of universal apices

Count assignments from the 2700 universal choices by set partitions. The full count also permits vertices touching part of the copy.

       colors      partitions             assignments
            1               1                    2700
            2               7                51011100
            3               6            117966812400
            4               1          53026082173800

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P810.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S810
    theorem apices : 3240-4*54=3024  /\  4 <= 2700 := by decide
    theorem partitions :
        2700+7*2700*2699+6*2700*2699*2698+2700*2699*2698*2697=2700^4 := by decide
    #print axioms apices
    #print axioms partitions
    end S810

