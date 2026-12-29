# Two projections behind the price of a zero-direction cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For nonempty odd support with zero directions, a minimal cover of size w through 57 forces B at least w times the difference of 112 and w.

## III   Supports and weights with zero directions

Let H mark odd tables, A host adjacency, W a minimal cover and L its complement. Vanishing directions give H equal to AH plus HA by Study 655. Take T and X to be the exterior-to-interior blocks of H and A.

    X T^t = T X^t       T = X S       S = S^t

The first identity is the exterior principal block. Each cover vertex has a private row since w is at most 57. Apply two private rows and then an arbitrary row against a private one as in Study 663. Rows of the recovered S are restricted H rows of private points and have even weight. Minimality makes every T column nonempty and hence every S column nonempty.

Zero-extend one column of S. Its weight k lies from two through 56. Multiplication by A gives weight at least 112 by Study 711. Restricting back to L loses at most w positions and yields the T column. Adding columns counts each crossing once.

    B >= w(112-w)

## Scope of verification

Lean checks the even weights and the cost of restricting the projection back to crossings.

For each cover size compare projected column costs with a single distance test.

## Projection cost per column

For each cover size compare projected column costs with a single distance test.

     w    min weight    projected     single     total
    24             2           88         34      2112
    25             2           87         33      2175
    26             2           86         32      2236
    27             2           85         31      2295
    28             2           84         30      2352
    29             2           83         29      2407
    30             2           82         28      2460
    31             2           81         27      2511
    32             2           80         26      2560
    33             2           79         25      2607
    34             2           78         24      2652
    35             2           77         23      2695
    36             2           76         22      2736
    37             2           75         21      2775
    38             2           74         20      2812
    39             2           73         19      2847
    40             2           72         18      2880
    41             2           71         17      2911
    42             2           70         16      2940
    43             2           69         15      2967
    44             2           68         14      2992
    45             2           67         13      3015
    46             2           66         12      3036
    47             2           65         11      3055
    48             2           64         10      3072
    49             2           63          9      3087
    50             2           62          8      3100
    51             2           61          7      3111
    52             2           60          6      3120
    53             2           59          5      3127
    54             2           58          4      3132
    55             2           57          3      3135
    56             2           56          2      3136
    57             2           55          1      3135

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P721.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S721
    theorem rangeCost : forall  i : Fin 29, 0 < i.val  -> 
        112 <= 2*i.val*(58-2*i.val) := by decide +kernel
    theorem cross (w k c : Nat) (x : 0 < k) (y : k <= w)
        (q : k%2=0) (z : w <= 57) (h : k*(58-k) <= c+w) :
        112-w <= c := by
      have a := rangeCost <k/2,by omega> (by dsimp; omega)
      dsimp only at a
      rw [show 2*(k/2)=k by omega] at a
      omega
    #print axioms rangeCost
    #print axioms cross
    end S721

