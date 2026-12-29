# The exact cost function on a four-point star

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For any six-bit demand on a star the minimum number of internal faces plus residual single edges can be found with zero, one or two faces. An intersection formula suffices.

## I   Triple representations of one Petersen copy

Each star of Study 802 is a complete graph on four vertices. Let Q be the desired odd set on its six edges. A triangular face costs one and toggles three edges. Each remaining mismatch costs one, corresponding to a triple with two copy vertices and one outside vertex.

Write h for the size of Q, a for its largest intersection with a triangular edge set and b for the corresponding maximum over four-cycles. The local optimum is

    c(Q) = min(h, h+4-2a, h+6-2b)

Any two faces share an edge and yield a four-cycle by symmetric difference. All three cycles occur. The sum of all faces has zero boundary since each edge occurs twice. Complementation saves two for three faces and four for four faces. Counting intersections gives the remaining costs.

## Parity of the price

Each added face increases the fee by one and changes the residual size by an odd number. Every price has parity h. A nonoptimal selection therefore loses at least two.

## Scope of verification

Lean checks complementarity and truncation for 64 demands and 16 selections.

Group demands by size and price. Count the least and greatest numbers of optimizers in each class.

## Prices of all demands

Group demands by size and price. Count the least and greatest numbers of optimizers in each class.

      edges     cost    demands     least     most
          0        0          1         1        1
          1        1          6         1        1
          2        2         15         1        2
          3        1          4         1        1
          3        3         16         4        5
          4        2         15         1        2
          5        3          6         4        4
          6        4          1        10       10

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P803.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S803
    def bit (m i : Nat) := m/2^i%2
    def boundary (m : Nat) := (if bit m 0=1 then 7 else 0) ^^^
        (if bit m 1=1 then 25 else 0) ^^^ (if bit m 2=1 then 42 else 0) ^^^
        (if bit m 3=1 then 52 else 0)
    def weight (m : Nat) := bit m 0+bit m 1+bit m 2+bit m 3+bit m 4+bit m 5
    def fee (q m : Nat) := weight m+weight (q ^^^ boundary m)
    theorem complements : forall  i : Fin 16,
        boundary i.val=boundary (15-i.val)  /\ 
        weight i.val+weight (15-i.val)=4 := by decide +kernel
    theorem price : forall  i : Fin 64, forall  j : Fin 16,
        fee i.val j.val%2=weight i.val%2  /\ 
        (2 < weight j.val  ->  fee i.val (15-j.val)+2 <= fee i.val j.val) := by 
        decide +kernel
    #print axioms complements
    #print axioms price
    end S803

