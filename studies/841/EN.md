# Path centers and extra positions for three partners

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions and active weights two or at least 56, if light columns use exactly three partners, the light count is at most twice the excess support over 165 plus two.

## V   Copy bounds and zero-copy tests

Let u be the size of the active set U of H. Call columns of weight two light and let W be the union of their partners, of size three. Each partner has at least 56 active neighbors by Study 656. Their host neighborhoods occupy at least 165 points of U. The host induces a forest on W.

At a forest vertex y of degree at most one, a light neighbor must use the other two partners since H avoids host edges. Their center differs from y. Uniqueness of a common neighbor then permits at most one such light point. If every degree is low this gives at most u less 165 plus three.

## Saving a position without a degree-two center

With an edge in W its endpoint neighborhoods are disjoint, raising the union to 166. With no edge and union exactly 165 the three centers are active and distinct, and the three partners themselves are outside the union. Thus u reaches 168. Either observation gives the claimed bound.

For a path, each light neighbor x of the center y uses the leaves. As in Study 819 it needs another active neighbor b touching neither leaf nor y. Distinct x require distinct b by absence of quadrangles. There are at most u less 165 such x. Add one at each leaf and all points outside the union.

## Scope of verification

Lean combines neighborhood counts and extra positions. The program enumerates all forests on three vertices.

Enumerate possible degree-two centers and low-degree points by edge set.

## Exceptional centers in three-vertex forests

Enumerate possible degree-two centers and low-degree points by edge set.

       mask   edges   centers   other
          0       0         0       3
          1       1         0       3
          2       1         0       3
          3       2         1       2
          4       1         0       3
          5       2         1       2
          6       2         1       2

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P841.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S841
    theorem path (u v l j : Nat) (a : 165 <= v)
        (p : (166 <= u  /\  l+v <= u+3)  \/ 
          (j+v <= u  /\  l+v <= u+2+j)) :
        l+328 <= 2*u := by omega
    #print axioms path
    end S841

