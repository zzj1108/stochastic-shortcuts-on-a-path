# Endpoint deficits from half distance and a sparse cover

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a rectangular annihilation problem, vertices of degree strictly above half distance cover every edge when four times the edge count is below the squared distance parameter. A product retains the individual degree deficits.

## I   Rectangular annihilation and small covers

Take a binary matrix T with column weight at least g minus one and pairwise intersections at most one. A simple graph J on its columns has t edges and satisfies the identity below. For a hypothetical degree-57 Moore graph take adjacency A for T, odd tables H for J and 58 for g by Study 639.

    T J T^t = 0

Take an edge of degrees k and l both at most half distance. Select g minus one hits on the root column. Each row of TJ is a kernel word. A nonzero one weighs at least g since the hits of a single column need different partners.

The other input columns are disjoint across hits. A zero row costs at least k additional degrees and cancels the chosen neighbour, allowing at most l minus one zero rows. A surviving row costs at least g minus k. Using all cheaper cancellations and restoring the root degree yields the budget of Study 691.

    2t >= gk+(g-l)(g-2k)
    4t >= g^2+(g-2k)(g-2l)

Both factors are nonnegative, giving the cover. At distance 58 with even degrees both low degrees are at most 28, forcing four times the edge count to be at least 3368. Thus 840 odd tables admit this cover even when the mean degree alone gives little information.

## Scope of verification

Lean checks the integer conversion from a local budget to a cover. Column intersections enter the derivation in the text.

At distance 58 fix the smaller degree and vary its partner up to 29 to find the extreme local floors.

## Integral endpoint floors

At distance 58 fix the smaller degree and vary its partner up to 29 to find the extreme local floors.

     k    low partner    min edges    max edges
     1              1          841         1625
     2              2          841         1570
     3              3          841         1517
     4              4          841         1466
     5              5          841         1417
     6              6          841         1370
     7              7          841         1325
     8              8          841         1282
     9              9          841         1241
    10             10          841         1202
    11             11          841         1165
    12             12          841         1130
    13             13          841         1097
    14             14          841         1066
    15             15          841         1037
    16             16          841         1010
    17             17          841          985
    18             18          841          962
    19             19          841          941
    20             20          841          922
    21             21          841          905
    22             22          841          890
    23             23          841          877
    24             24          841          866
    25             25          841          857
    26             26          841          850
    27             27          841          845
    28             28          841          842
    29             29          841          841

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P701.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S701
    theorem splitCost (g k l t : Int)
        (h : g*k+(g-l)*(g-2*k) <= 2*t) :
        g*g+(g-2*k)*(g-2*l) <= 4*t := by
      have e : g*g+(g-2*k)*(g-2*l) = 2*(g*k+(g-l)*(g-2*k)) := by
        have twice : forall  x : Int, 2*x=x+x := by intro x; omega
        simp only 
        [twice,Int.sub_mul,Int.mul_sub,Int.mul_add,Int.add_mul,Int.mul_comm l 
        g,Int.mul_comm k l, Int.mul_comm k g]
        omega
      omega
    theorem cover (g k l t : Int)
        (h : g*k+(g-l)*(g-2*k) <= 2*t) (s : 4*t < g*g) :
        g < 2*k  \/  g < 2*l := by
      have e := splitCost g k l t h
      by_cases a : g < 2*k
      * exact Or.inl a
      by_cases b : g < 2*l
      * exact Or.inr b
      have p := Int.mul_nonneg (show 0 <= g-2*k by omega) (show 0 <= g-2*l by 
        omega)
      omega
    #print axioms splitCost
    #print axioms cover
    end S701

