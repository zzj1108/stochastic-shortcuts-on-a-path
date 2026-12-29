# Copies with disjoint nonedge sets and shared triples

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Among copies sharing no nonedge, exterior contributions from an odd-weight triple can be shared at most three times. Counting shared uses yields a packing bound with slack.

## II   Overlaps and odd corrections

Choose n induced Petersen copies, no two sharing a nonedge. Test each against the odd-weight family U of Study 801. Let r count missing M pairs over the copies and I count triples wholly contained in a selected copy.

An internal hit uses all three pairs and cannot meet a second copy in two points. Among remaining triples write a(j) for those meeting exactly j copies in two points each. Every hit uses a different nonedge, so j is at most three.

    20n <= r+I+a(1)+2a(2)+3a(3)
    20n+2I+3a(0)+2a(1)+a(2) <= r+3F

The first line sums Study 812. For vertex-disjoint copies, two double hits would require four vertices, so F plus r reaches twenty times n. Under pair disjointness alone, the first line records exactly which sharing reduces the charge.

## Scope of verification

Lean verifies elimination and rounding of repeated charges. Disjoint nonedge sets give the sharing cap.

Enumerate all distributions of one to twelve items over four contact types and check the charge difference.

## Distribution of contacts

Enumerate all distributions of one to twelve items over four contact types and check the charge difference.

       size    distributions    max sharing gain
          1                4                   2
          2               10                   4
          3               20                   6
          4               35                   8
          5               56                  10
          6               84                  12
          7              120                  14
          8              165                  16
          9              220                  18
         10              286                  20
         11              364                  22
         12              455                  24

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P813.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S813
    theorem packing (n r I a b c d F : Nat) (p : I+a+b+c+d=F)
        (q : 20*n <= r+I+b+2*c+3*d) :
        20*n+2*I+3*a+2*b+c <= r+3*F  /\  (c+d=0  ->  20*n <= r+F) := by omega
    theorem ceilThird (F : Nat) (a : F%2=0) (p : 20 <= 3*F) : 8 <= F := by omega
    #print axioms packing
    #print axioms ceilThird
    end S813

