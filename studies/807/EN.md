# Even subgraphs classify optimal apex assignments

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For fixed optimal faces shortest fillings correspond to constrained edge colorings. Each color induces an even graph and has an exact eligibility test.

## I   Triple representations of one Petersen copy

Let R be the residual graph of Study 806. At length twenty each residual edge has exactly one exterior completion q and every nonresidual edge has none. Each residual edge needs at least one occurrence and any additional one would exceed the budget. Use q as its color.

For edge uv the color q is eligible precisely when it avoids adjacency to u, v and their unique centre inside the copy. If q touches vertex a of the copy, the excluded edges are the six through a and three centered at a, without overlap.

## All external constraints

Pair qv is absent from the boundary exactly when the q-colored degree of v is even. No exterior pair receives a contribution. Thus each color class is even and conversely any such eligible coloring constructs a filling.

Every nonempty class contains a cycle. Since R has at most fifteen edges, there are at most five colors. Attainment depends on simultaneous triangle closure across the five stars.

## Scope of verification

Lean derives absence of repetitions and a color cap from residual counts. The edgewise bijection is in the text.

For a Petersen copy in the degree-seven model compute the admissible nonedges for forty exterior vertices using both direct and centre tests.

## Eligible edges at exterior vertices

For a Petersen copy in the degree-seven model compute the admissible nonedges for forty exterior vertices using both direct and centre tests.

       touched    apices     eligible    excluded
             0         4           21           9
             1         4           21           9
             2         4           21           9
             3         4           21           9
             4         4           21           9
            25         4           21           9
            26         4           21           9
            27         4           21           9
            28         4           21           9
            29         4           21           9

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P807.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S807
    theorem uniqueUse (a b l : Nat) (h : a+b=l) (u : l <= a) :
        b=0  /\  l=a := by omega
    theorem cap (r c : Nat) (h : 3*c <= r) (u : r <= 15) :
        c <= 5  /\  (c=5  ->  r=15) := by omega
    theorem exclude : 30-6-3=21  /\  10*(7-3)=40 := by decide
    #print axioms uniqueUse
    #print axioms cap
    #print axioms exclude
    end S807

