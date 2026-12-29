# A charge of fifty-six per nonzero third-layer row

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Even without symmetric directions each nonzero row of AH in the third layer requires at least 56 additional units in its neighbourhood. This bounds their count by the surplus.

## III   Global bounds and odd corrections

Take z in the third layer Z. Let v be its V weight and c the sum of H degrees over its neighbours. A nonzero AH row is a nonzero kernel word by vanishing AHA, hence weighs at least 58. Study 771 also identifies it with the V row times F, making v positive and even.

At v at most 56 the closed-neighbourhood bound gives c at least 112. Otherwise both v and c reach 58. In particular their sum reaches 114.

    v+c <= k(z)+d(z)+sum_{a adjacent z}(k(a)+d(a))

This support bound for H plus D plus AD needs no equality of indegree and outdegree. By Study 773 exactly 29 neighbours are in Y, leaving a cost of at least 56 after subtracting the base 58.

## Column multiplicity

A Y point has 28 neighbours in Z. A Z point has 28 there and can count itself once more. Total w in Study 774 is at most four times s. For n nonzero Z rows,

    56n <= 116s

## Scope of verification

Lean checks the small and large weight alternatives and the sum over the third layer.

Combine kernel distance and the closed-neighbourhood estimate over positive even weights and record the low-cost positions.

## Joint cost for a closed-neighbourhood image

Combine kernel distance and the closed-neighbourhood estimate over positive even weights and record the low-cost positions.

      weight    image floor    cost above 58
           2            112               56
           4            216              162
          10            480              432
          20            760              722
          30            840              812
          40            720              702
          50            400              392
          56            112              110
          58             58               58
          60             58               60
          62             58               62
          64             58               64
          66             58               66
          68             58               68
          70             58               70
          72             58               72
          74             58               74
          76             58               76
          78             58               78
          80             58               80
          82             58               82
          84             58               84
          86             58               86
          88             58               88
          90             58               90
          92             58               92
          94             58               94
          96             58               96
          98             58               98
         100             58              100
         102             58              102
         104             58              104
         106             58              106
         108             58              108
         110             58              110
         112             58              112
         114             58              114

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P776.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S776
    theorem charge (v c w : Nat) (e : v%2=0) (p : 0 < v) (l : 58 <= c)
        (a : v <= 56  ->  112 <= c) (h : v+c <= 58+w) : 56 <= w := by omega
    theorem total (n a b s : Nat) (h : 56*n <= 28*a+29*b)
        (t : a+b <= 4*s) : 56*n <= 116*s := by omega
    #print axioms charge
    #print axioms total
    end S776

