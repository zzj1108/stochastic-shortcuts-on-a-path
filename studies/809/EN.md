# Maximum colors for every residual graph

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The largest number of apices in an optimal filling equals the maximum number of simple cycles partitioning the residual graph. We enumerate all 16807 graphs without identifying isomorphic cases.

## I   Triple representations of one Petersen copy

By Study 807 every nonempty color class is even. Walk along unused edges from a nonisolated vertex until the first repeated vertex yields a simple cycle. Deleting it preserves even degrees, so iteration exhausts the graph. The color count is thus bounded by the size of some cycle decomposition.

Conversely assign a different universal apex to each cycle. Study 804 provides 2700 and size alone allows at most five cycles. Study 808 excludes five. Thus the maximum can be computed without the remaining host edges.

## Completeness

Let C(R) denote the maximum, zero for the empty graph. The first edge belongs to a unique cycle of any decomposition, giving

    C(R)=1+max { C(R minus L) : L a cycle containing first edge }

The program retains every length profile, allowing inspection of short-cycle branches. Among ten-edge graphs 132 admit only one apex. Exactly ten twelve-edge graphs admit four.

## Scope of verification

Lean verifies the sum bound for cycle lengths. Python recursion computes the complete distribution.

Fix the first edge, enumerate each simple cycle through it and recurse after deleting the cycle. Cache by sorted residual edges.

## Distribution by size and maximum colors

Fix the first edge, enumerate each simple cycle through it and recurse after deleting the cycle. Cache by sorted residual edges.

     edges     max colors     graphs
        10              1        132
        10              2         96
        10              3         15
        11              2       1320
        11              3        300
        12              2       2100
        12              3       2210
        12              4         10
        13              3       5640
        13              4        120
        14              3       3375
        14              4        465
        15              3        444
        15              4        580

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P809.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S809
    theorem lengths (L : List Nat) (p : forall  i  in  L, 3 <= i) :
        3*L.length <= L.sum := by
      induction L with
      | nil => decide
      | cons a l ih =>
        have x := p a (by simp)
        have y := ih (fun i h => p i (by simp [h]))
        simp only [List.length_cons,List.sum_cons]
        omega
    theorem equal (n e : Nat) (h : 3*n <= e) (p : 4 <= n) (q : e <= 12) :
        n=4  /\  e=12 := by omega
    #print axioms lengths
    #print axioms equal
    end S809

