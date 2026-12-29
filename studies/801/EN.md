# From table corrections to boundaries of separated triples

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The odd correction graph is a binary boundary of separated triples. A cut formula retains the exact cancellations and isolates the contribution from copy multiplicities.

## I   Triple representations of one Petersen copy

Let X be a hypothetical simple graph with parameters (3250,57,0,1). A separated triple is independent and has no common neighbor. Define the boundary of a family of such unordered triples as the set of pairs covered an odd number of times. Symmetric difference of families gives symmetric difference of boundaries.

Following Study 800 let e count even transports, T count transpositions and p count copies through a nonedge. Write H, M and Z for the parity graphs of e, the correction T less e, and p. The weight w of a triple is its transposition count less its even indicator, independent of starting point and orientation. Let U consist of odd weights and put F equal to its size.

    p+T=1540       M=boundary(U)       H=M xor Z

At a fixed nonedge the weights of incident triples sum to its table correction. Reduction modulo two gives the middle formula. Each triple contributes zero or two incidences at each vertex, so M has even degrees.

## Exact cut loss

Fix a vertex set S. Write f for members of U meeting both sides. Let n(i) be the multiplicity of crossing pair i in U. Denote the cut sizes of M, H and Z by m, b and z respectively.

    2f = m + 2 sum_i floor(n(i)/2)       b <= m+z

Every crossing triple supplies exactly two crossing pairs. Repetitions on the cut therefore consume a separate allowance. In particular b is bounded by twice F plus z even when the choice of cut uses no knowledge of U.

## Scope of verification

Lean verifies parity aggregation on lists and the integer cut implications. Transport composition and copy counting use revised Study 621 and Study 798.

Take a deterministic subfamily of separated triples on the Petersen graph and check every cut. Repeat with singleton cuts of the Hoffman-Singleton graph.

## Every cut of a small model

Take a deterministic subfamily of separated triples on the Petersen graph and check every cut. Repeat with singleton cuts of the Hoffman-Singleton graph.

     degree   triples     support    cuts     max loss    tight
          3        12          18    1024            9        2
          7      4190         492      50          260        0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P801.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S801
    def pairs (L : List Nat) := (L.map (fun n => n/2)).sum
    def bits (L : List Nat) := (L.map (fun n => n%2)).sum
    theorem splitCounts (L : List Nat) : L.sum=bits L+2*pairs L := by
      induction L with
      | nil => decide
      | cons n l ih =>
        simp only [bits,pairs,List.map_cons,List.sum_cons] at ih |-
        omega
    theorem cut (L : List Nat) (f F b z : Nat) (a : L.sum=2*f)
        (h : f <= F) (t : b <= bits L+z) :
        bits L%2=0  /\  b+2*pairs L <= 2*F+z := by
      have q := splitCounts L
      omega
    #print axioms splitCounts
    #print axioms cut
    end S801

