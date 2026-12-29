# Projection without symmetric directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The projection of Study 751 survives asymmetric directions. What cancels the additional term is a cut label fixed by adjacency.

## III   Global bounds and odd corrections

Let A be host adjacency and F identity plus A. Before invoking symmetry, Section 3 of Study 655 obtains a symmetric edge matrix L with row sum g. Write H for odd pairs and D for AH restricted to host edges. Use binary arithmetic.

    H+AH+HA=FLF      D=L+diag(g)A       Ag=g

The last identity follows because g is A applied to an even vector and A squared equals A plus the all-ones matrix J. Substitution reduces the difference term directly.

    F diag(g) A F = F diag(g) J = (Fg) 1^t = 0

Complementing the cut adds a constant killed by F. Direction rows are even by parity of odd-degree vertices in each angle. Columns are even since each H row is even and every partner has a unique centre.

## Which degrees still differ

Consequently V equal to H plus FD still satisfies AV equal to VF equal to AH. The weight formula of Study 752 needs adjustment since returns use indegree and the added row uses outdegree.

## Scope of verification

Lean checks binary expansion, fixed-label cancellation and independence of the constant choice.

Test all labels on the cubic model and sums of two columns on the degree-seven model, checking cancellation row by row.

## Fixed labels on small models

Test all labels on the cubic model and sums of two columns on the degree-seven model, checking cancellation row by row.

     degree    labels checked   largest support    nonzero errors
          3               32                10                 0
          7             1225                14                 0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P771.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S771
    theorem cancel (g ag : Bool) (h : g=ag) : (g ^^ ag)=false  /\ 
        ((!g) ^^ (!ag))=false := by subst ag; cases g <;> decide
    theorem matrix (d l g a : Bool) (h : d=(l ^^ g ^^ a)) (p : g=a) :
        d=l := by subst a; subst d; cases g <;> cases l <;> decide
    #print axioms cancel
    #print axioms matrix
    end S771

