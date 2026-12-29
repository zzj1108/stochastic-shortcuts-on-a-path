# The cover theorem below a quarter square

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Below the quarter-square threshold the vertices above half distance number less than half distance. They cover all edges and each has at least g minus w neighbours outside the cover.

## I   Rectangular annihilation and small covers

In the binary rectangle of Study 701 let W comprise vertices of degree above half of g, w its size and t the edge count. Studies 701 through 703 show W is a cover with crossing degrees at least g minus w. For the empty graph take the empty cover.

Suppose w reaches half distance. The heavy degree sum is at least wg divided by two. The light degree sum equals the crossing edge count and is at least w times the difference of g and w.

    4t >= 3wg-2w^2 = g^2 + (2w-g)(g-w)

Since w is below g the last product is nonnegative, a contradiction. Counting the crossing edges now gives

    2w < g       t >= w(g-w)

## Integrality and sharpness

The product increases strictly up to half distance. Flooring the smaller quadratic root converts an edge bound directly to a cover bound. Take the edge-vertex incidence matrix of a complete graph for T and a complete bipartite graph with parts w and g minus w for J.

J is the sum of the two ordered outer products of the all-ones column and one part indicator. T kills the all-ones column. This realizes equality and shows why host information is needed.

## Scope of verification

Lean proves the half-distance exclusion and product bound from crossing budgets.

For distance 58 separate degree budgets on the two sides.

## Minimum costs in the sparse range

For distance 58 separate degree budgets on the two sides.

     w     heavy      light     min t    strict
     1        57         57        57         1
     2       112        112       112         1
     3       165        165       165         1
     4       216        216       216         1
     5       265        265       265         1
     6       312        312       312         1
     7       357        357       357         1
     8       400        400       400         1
     9       441        441       441         1
    10       480        480       480         1
    11       517        517       517         1
    12       552        552       552         1
    13       585        585       585         1
    14       616        616       616         1
    15       645        645       645         1
    16       672        672       672         1
    17       697        697       697         1
    18       720        720       720         1
    19       741        741       741         1
    20       760        760       760         1
    21       777        777       777         1
    22       792        792       792         1
    23       805        805       805         1
    24       816        816       816         1
    25       825        825       825         1
    26       832        832       832         1
    27       837        837       837         1
    28       840        840       840         1
    29       870        841       856         0
    30       900        840       870         0
    31       930        837       884         0
    32       960        832       896         0
    55      1650        165       908         0
    56      1680        112       896         0
    57      1710         57       884         0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P704.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S704
    theorem half (g w t : Nat) (s : w <= g) (p : 4*t < g*g)
        (h : w*g+2*(w*(g-w)) <= 4*t) : 2*w < g := by
      apply Nat.lt_of_not_ge
      intro a
      have x := Nat.mul_le_mul_right (g-w) a
      rw [Nat.mul_assoc] at x
      have y : g*(g-w)+g*w=g*g := by rw [<- Nat.mul_add]; congr 1; omega
      rw [Nat.mul_comm g w] at y
      omega
    theorem strict (g w v : Nat) (a : w < v) (b : 2*v <= g) :
        w*(g-w) < v*(g-v) := by
      have p := Nat.mul_lt_mul_of_pos_left (show w < g-v by omega)
        (show 0 < v-w by omega)
      have e := congrArg (fun x : Nat => x*(g-v)) (show v=w+(v-w) by omega)
      have h := congrArg (fun x : Nat => w*x) (show g-w=(g-v)+(v-w) by omega)
      simp only [Nat.add_mul, Nat.mul_add] at e h
      rw [Nat.mul_comm (v-w) w] at p
      omega
    #print axioms half
    #print axioms strict
    end S704

