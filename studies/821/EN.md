# A joint row charge for odd and directed degrees

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With symmetric directions, a nonzero projection costs at least 114 in two neighborhood degree sums and one vertex degree. A zero projection still splits into two types.

## III   Symmetric directions and projections

Let H be the odd-table graph and D the binary restriction of host adjacency A times H to edges. Assume symmetric D and define V as H plus the product of identity plus A with D. Study 751 gives

    AV=AH=V(I+A)           AHA=0

Fix a root x with H and D degrees k and d. At a host neighbor y let c and t sum H and D degrees over its neighborhood and b be its own H degree. Charge c plus t plus b. The even weight v of its V row is at most t plus b.

A nonzero AH row belongs to the kernel of A, so its weight lies between 58 and c. For v at most 56 the closed-neighborhood estimate further gives c at least 112 and v is at least two. For v at least 58 the price already reaches 116.

## Two sources of vanishing

At zero AH each of the k positions of the root needs cancellation, so c reaches twice k. A nonzero V row annihilated by identity plus A has weight at least 58 by the same neighborhood bound. For a zero V row, b equals t and both reach d.

    AH nonzero     114      AH zero, V nonzero     2k+58
    V zero         2(k+d)

## Scope of verification

Lean derives the three prices from weight conditions. Projection and minimum support use Studies 647, 711 and 751 to 755.

For even row weights of V compare 58 with the closed-neighborhood quadratic floor.

## Input split for a nonzero projection

For even row weights of V compare 58 with the closed-neighborhood quadratic floor.

       weight   image floor   joint price
            2           112           114
            4           216           220
            6           312           318
            8           400           408
           10           480           490
           18           720           738
           28           840           868
           30           840           870
           40           720           760
           50           400           450
           52           312           364
           54           216           270
           56           112           168
           58            58           116
           60            58           118
           62            58           120

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P821.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S821
    theorem charge (v c t b k d : Nat) (a : v <= t+b)
        (p : 0 < v  ->  v <= 56  ->  112 <= c) (e : v%2=0) :
        (0 < v  ->  58 <= c  ->  114 <= c+t+b)  /\ 
        (58 <= v  ->  2*k <= c  ->  2*k+58 <= c+t+b)  /\ 
        (2*k <= c  ->  d <= t  ->  t=b  ->  2*(k+d) <= c+t+b) := by omega
    #print axioms charge
    end S821

