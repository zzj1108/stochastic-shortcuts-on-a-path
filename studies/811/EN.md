# Parity errors for an arbitrary family of copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

One can convert an odd correction filling into an odd-table filling and conversely. The two minimum lengths differ by at most twenty times the copy count.

## II   Overlaps and odd corrections

Let l(Q) denote the minimum size of a family of separated triples with boundary Q, defined for representable graphs. Symmetric difference of two fillings represents the symmetric difference of their boundaries. Common triples must be deducted twice.

In Study 801 the F odd-weight triples fill M and Z is the symmetric difference of the Petersen nonedge sets. Apply Study 805 separately to each copy with arbitrary apices. Since H is the symmetric difference of M and Z,

    l(Z) <= 20P       abs(l(H)-l(M)) <= l(Z)       l(H) <= F+20P

Allowing centered triples would replace twenty by ten but lose the transport interpretation. For conversion with a single abstract copy, setting M empty shows by Study 805 that twenty cannot decrease. This tests the conversion rule alone.

## Scope of verification

Lean checks parity conversion and both length comparisons. Construction uses Study 805.

Vary internal faces for one copy with an isolated apex and compare two shortest fillings by symmetric difference.

## Cancellation in small families

Vary internal faces for one copy with an isolated apex and compare two shortest fillings by symmetric difference.

       difference    ordered pairs     saved
                0               10        40
                4               30        36
                6               60        34

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P811.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S811
    theorem toggle (a b : Bool) : ((a ^^ b) ^^ b)=a := by
      cases a <;> cases b <;> decide
    theorem transfer (h m z F P : Nat) (a : h <= m+z) (b : m <= h+z)
        (c : z <= 20*P) (d : m <= F) :
        h <= F+20*P  /\  m <= h+20*P  /\  h <= m+20*P := by omega
    #print axioms toggle
    #print axioms transfer
    end S811

