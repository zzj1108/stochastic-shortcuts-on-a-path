# Connectivity for four residual graphs

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

After at most 1314 deletions a residual graph of minimum degree at least 13 is connected. This allows separate ratio cancellation at four thresholds.

## V   Copy incidences and obstructions

The host has no triangles or quadrilaterals. In the residual graph each first neighbor of any root has at least k less one other neighbors. They are all distinct and outside the first layer. A component therefore has at least one plus k squared vertices.

If disconnected take a smallest component of size a against the remaining b vertices. Retaining at least 1936 vertices with k at least 13 gives

    a >= 170        b >= 968
    13225 ab <= 225(3250-a)(3250-b)

The last inequality is the empty cut estimate of Study 789. The lower bound on its left already exceeds the upper bound on its right, proving connectivity.

## Four separate applications

For s at most 1135 and at most 179 further deletions the order condition holds. Peel separately at 13, 16, 19 and 22, restarting from the same initial set. The four residual graphs need share neither their edge ratios nor their boundary rows.

## Scope of verification

Lean checks the two-layer count, the two-part mixing contradiction and the retained order.

At residual order 1936 compare two-layer component bounds with the mixing gap against at least 968 vertices.

## Critical small components

At residual order 1936 compare two-layer component bounds with the mixing gap against at least 968 vertices.

         k     tree size      mixing gap    excluded
         9            82      -576862000       False
        10           101      -323872250       False
        11           122       -44252000       False
        12           145       261998750        True
        13           170       594880000        True
        14           197       954391750        True
        15           226      1340534000        True
        16           257      1753306750        True
        17           290      2192710000        True
        18           325      2658743750        True
        19           362      3151408000        True
        20           401      3670702750        True
        21           442      4216628000        True
        22           485      4789183750        True

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P793.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S793
    theorem order (s x : Nat) (a : s <= 1135) (b : x < 180) :
        1936 <= 3250-s-x := by omega
    theorem tree (k : Nat) (a : 13 <= k) : 170 <= 1+k+k*(k-1) := by
      have t := Nat.mul_le_mul a (show 12 <= k-1 by omega)
      omega
    theorem connected (a b : Nat) (x : 170 <= a) (y : a <= b)
        (z : 1936 <= a+b) (h : 13225*(a*b) <= 225*((3250-a)*(3250-b))) : False := 
        by
      have c := Nat.mul_le_mul x (show 968 <= b by omega)
      have d := Nat.mul_le_mul (show 3250-a <= 3080 by omega)
        (show 3250-b <= 2282 by omega)
      omega
    #print axioms order
    #print axioms tree
    #print axioms connected
    end S793

