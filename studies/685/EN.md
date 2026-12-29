# One vertex set covers deviations and unifies edge ratios

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch record the exceptional degree and two host neighborhood counts at each vertex. A set defined by these data must contain at least 600 vertices. Spectral rank enters only at the end, leaving the local threshold adjustable.

## 1   Using both orientations of a pair

As in Study 684 let S be the deviation endpoints, E their complement, r the exceptional degree and q host degree into S. For integer k from two through 56 let C contain all points with at most k good neighbors and let a count neighbors in C. Define

    X={v : r(v)>k} union {v : q(v)+a(v) >= 57-k}

If an exceptional pair uv avoids X use each endpoint in turn to start a reference path. Adding yields

    q(u)+a(u)+r(u) + q(v)+a(v)+r(v) >= 114

Both groups would be at most 56. Thus X covers every exceptional nonedge. Pairing the inequalities saves the need for two separate deletion thresholds for q and a.

## 2   Host edges in the complement

The set X contains C, so each retained vertex has more than k good neighbors. These may lie inside X. On any retained edge vw with v in S, Study 684 makes its incoming ratio at w equal to the local value there. If v is good this holds by definition. Reverse the endpoints. Local values agree for symmetric signings and both vanish for skew signings.

Each connected component therefore admits one common ratio. Values on different components cannot simply be identified.

## 3   At most fourteen vertices off a giant

Suppose X contains at most 599 vertices. At least 2651 remain. By Study 671 two parts with no edges between them obey

    3249ab <= 64(3250-a)(3250-b)

If every component has at most 1325 vertices, combine components until first reaching 663. The union has at most 1988 vertices and its complement at least 663, violating the inequality. Thus a component has size b at least 1326. Let a count all others. Lower bounds 1326, 2561 and 2634 on b successively yield upper bounds 90, 17 and 14 on a. Each update uses the lower bound on their sum.

## 4   Rank contradiction

Choose the giant's ratio h. Nonedges there have no deviation, edge ratios coincide and the diagonal vanishes. The support of Q minus hG is covered by X and the remaining components, at most 613 vertices. This contradicts Study 683.

Lean checks bilateral addition, iterative component bounds and cover arithmetic. The program enumerates smaller sides directly. Propagation of local ratios appears in Section 2.

## Direct scan of component losses

Fix deletions and maximize the minor side allowed by mixing.

       x   left   minor   cover     gap
     586   2664      14     600      14
     587   2663      14     601      13
     588   2662      14     602      12
     589   2661      14     603      11
     590   2660      14     604      10
     591   2659      14     605       9
     592   2658      14     606       8
     593   2657      14     607       7
     594   2656      14     608       6
     595   2655      14     609       5
     596   2654      14     610       4
     597   2653      14     611       3
     598   2652      14     612       2
     599   2651      14     613       1
     600   2650      14     614       0
     601   2649      14     615      -1
     602   2648      14     616      -2
     603   2647      14     617      -3
     604   2646      14     618      -4

## Limits for retaining both endpoints

Test the two-way contradiction with both neighborhood sums below threshold.

       k     cut    pairs
       2      55     3025
       3      54     2916
       4      53     2809
       5      52     2704
       6      51     2601
       7      50     2500
       8      49     2401
       9      48     2304
      10      47     2209
      11      46     2116
      12      45     2025
      13      44     1936
      14      43     1849
      15      42     1764
      16      41     1681
      17      40     1600

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P685.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S685
    theorem combined (u v a b x y : Nat)
        (l : 57 <= v+x+a) (r : 57 <= u+y+b) :
        57 <= u+x+a  \/  57 <= v+y+b := by omega
    def separated (a b : Nat) : Prop :=
      3249*a*b <= 64*(3250-a)*(3250-b)
    theorem cap (a b m n : Nat) (h : separated a b)
        (x : m <= a) (y : n <= b)
        (z : 64*(3250-m)*(3250-n) < 3249*m*n) : False := by
      have p := Nat.mul_le_mul (Nat.mul_le_mul_left 3249 x) y
      have q := Nat.mul_le_mul
        (show 64*(3250-a) <= 64*(3250-m) by omega)
        (show 3250-b <= 3250-n by omega)
      unfold separated at h
      omega
    theorem partition (a b : Nat) (h : separated a b)
        (x : 663 <= a) (y : a <= 1988) (s : 2651 <= a+b) : False :=
      cap a b 663 663 h x (by omega) (by decide)
    theorem giant (a b : Nat) (h : separated a b)
        (s : 2651 <= a+b) (p : 1326 <= b) : a <= 14 := by
      have t1 : a <= 90 := Nat.le_of_not_gt fun x =>
        cap a b 91 1326 h x p (by decide)
      have t2 : a <= 17 := Nat.le_of_not_gt fun x =>
        cap a b 18 2561 h x (by omega) (by decide)
      exact Nat.le_of_not_gt fun x =>
        cap a b 15 2634 h x (by omega) (by decide)
    theorem floorSize (w a c : Nat) (minor : a <= 14)
        (r : 614 <= c) (bound : c <= w+a) : 600 <= w := by omega
    #print axioms combined
    #print axioms cap
    #print axioms partition
    #print axioms giant
    #print axioms floorSize
    end S685

