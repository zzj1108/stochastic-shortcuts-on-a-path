# Exactly twenty triples for the thirty nonedges

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the hypothetical degree-57 host the nonedges of a Petersen copy have separated filling length exactly twenty. Every representation uses at least ten triples with exactly two vertices in the copy.

## I   Triple representations of one Petersen copy

Fix an induced Petersen copy C and require a triple boundary equal to its full nonedge set. All other pairs must also occur evenly. Study 804 applies since every vertex has six internal nonneighbors.

Take i faces of a star. Since all four cancel, the boundary sizes from zero to four faces are zero, three, four, three and zero. If x counts triples with just two C vertices forming a pair in that star, then

    x >= 6-i(4-i)        i+x >= 4+(i-1)(i-2)

The least residual demand is two. The five stars have disjoint external charges and every internal face belongs to one star. At least ten external terms and twenty terms overall are necessary. Choose one face per star and cone the remaining edges to reach twenty.

## Why division misses the minimum

If triples with a common centre were allowed, the ten triangles on the five labels would cover every nonedge exactly once. Separation rules out all ten. At equality each star uses one or two faces and no triple meets the copy just once.

## Scope of verification

Lean proves aggregation of the five local budgets and classifies equality. Attainment uses Study 804.

List the boundary, deficit and fee for every four-bit mask of faces in a star defined by label intersection.

## All choices on one star

List the boundary, deficit and fee for every four-bit mask of faces in a star defined by label intersection.

      mask    faces     boundary    deficit    price
         0        0            0          6        6
         1        1            3          3        4
         2        1            3          3        4
         3        2            4          2        4
         4        1            3          3        4
         5        2            4          2        4
         6        2            4          2        4
         7        3            3          3        6
         8        1            3          3        4
         9        2            4          2        4
        10        2            4          2        4
        11        3            3          3        6
        12        2            4          2        4
        13        3            3          3        6
        14        3            3          3        6
        15        4            0          6       10

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P805.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S805
    def localOK (i x : Nat) := i <= 4  /\  6 <= x+i*(4-i)
    theorem point (i x : Nat) (h : localOK i x) :
        2 <= x  /\  4 <= i+x  /\  (i+x=4  ->  i=1  \/  i=2) := by
      unfold localOK at h
      have u : i=0  \/  i=1  \/  i=2  \/  i=3  \/  i=4 := by omega
      rcases u with a|a|a|a|a <;> subst i <;> simp at h <;> omega
    theorem add (L : List (Nat  x  Nat)) (h : forall  p  in  L, localOK p.1 p.2) :
        2*L.length <= (L.map Prod.snd).sum  /\ 
        4*L.length <= (L.map Prod.fst).sum+(L.map Prod.snd).sum := by
      induction L with
      | nil => decide
      | cons x xs ih =>
        have t := point _ _ (h x (by simp))
        have a := ih (fun p q => h p (by simp [q]))
        simp only [List.map_cons,List.sum_cons,List.length_cons]
        omega
    #print axioms point
    #print axioms add
    end S805

