# Why five apex colors cannot occur

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

A shortest representation uses at most four exterior vertices. A fifth color would force a fixed-point-free involution on five labels.

## I   Triple representations of one Petersen copy

Five colors in Study 807 require fifteen edges and a triangle in every color. By Study 806 every star then leaves a three-edge star. At label i let the centre have label ij and set f(i) equal to j.

Every residual triangle must come from a triangle on the five labels since a single residual star is acyclic. The edge from ij to ik in star i must close through jk. This holds for each of the three remaining k.

Thus all three edges joining ji to jk in star j occur. Their centre must be ji, giving f(j) equal to i. All labels would pair up, impossible for five labels.

## Colors versus internal faces

Colors record edges projected from exterior triples. Their triangles may have a common centre. Requiring those triangles themselves to be separated would invalidate the argument.

## Scope of verification

Lean checks the extremal size and the involution contradiction. The program enumerates all assignments independently.

Each label designates a different label. Count reciprocated labels and the assignments producing them.

## Returns in five-label assignments

Each label designates a different label. Count reciprocated labels and the assignments producing them.

      reciprocated    assignments    unmatched
                 0            444            5
                 2            520            3
                 4             60            1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P808.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S808
    theorem limit (c e a : Nat) (h : 3*c <= e) (u : e <= 15)
        (p : c=5  ->  e=15  ->  2*a=5) : c <= 4 := by omega
    theorem returns : forall  a : Fin 6, a.val*2 != 5 := by decide
    #print axioms limit
    #print axioms returns
    end S808

