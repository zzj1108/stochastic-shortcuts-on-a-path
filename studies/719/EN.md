# A direction-vanishing test across four cover sizes

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With a minimal cover through size 29 and at most 870 odd tables the exterior direction graph vanishes. The effective estimate changes between sizes 26 and 27.

## II   Adaptive covers of odd tables

Fix a minimal odd-table cover W. For symmetric directions with a nonempty exterior graph take its minimum positive degree d and total degree R. Set g to 58 minus w. The disjoint groups outside the two-layer tree in Study 694 give the lower bound. Allocation by kernel words in Study 718 gives the upper bound.

    R >= (g-1)(g-d) + (1+d^2)d
    R <= B        2R <= (g+2)(B-wg)

Through w equal to 26, d is at most 25. The first bound already exceeds 870 at g equal to 32. Smaller covers only increase cost. At sizes 27 through 29 the first bound alone is insufficient but the second cap still yields a contradiction.

## Limit of the test

This comparison only removes exterior directions. Enlarging the cover further requires extending common-cover rigidity in Study 665. The next part treats larger covers in the zero-direction case.

## Scope of verification

Lean checks all minimum degrees and combines the cover surplus constraints.

The last column bounds odd tables if an exterior direction survives. Interior directions are not yet considered.

## Comparing the opposing costs

The last column bounds odd tables if an exterior direction survives. Interior directions are not yet considered.

      w   g    best d   demand   required B
     18  40         4     1472         1472
     19  39         3     1398         1398
     20  38         3     1325         1325
     21  37         3     1254         1254
     22  36         3     1185         1185
     23  35         3     1118         1118
     24  34         3     1053         1053
     25  33         3      990          990
     26  32         3      929          929
     27  31         3      870          890
     28  30         3      813          891
     29  29         3      758          890
     30  28         3      705          887
     31  27         3      654          883
     32  26         3      605          876
     33  25         3      558          867
     34  24         3      513          856
     35  23         3      470          843

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P719.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S719
    def need (g d : Nat) := (g-1)*(g-d)+(1+d^2)*d
    theorem grid : forall  w d : Fin 30, 0 < d.val  ->  d.val < w.val  -> 
        let g := 58-w.val
        870 < need g d.val  \/  (g+2)*(870-w.val*g) < 2*need g d.val := by
      decide +kernel
    theorem vanish (w d R B : Nat) (size : w <= 29)
        (pos : 0 < d) (hi : d < w) (b : B <= 870)
        (cost : need (58-w) d <= R) (h : R <= B)
        (cap : 2*R <= (58-w+2)*(B-w*(58-w))) : False := by
      have x := grid <w,by omega> <d,by omega> pos hi
      dsimp only at x
      have a := Nat.mul_le_mul_left (58-w+2)
        (show B-w*(58-w) <= 870-w*(58-w) by omega)
      omega
    #print axioms grid
    #print axioms vanish
    end S719

