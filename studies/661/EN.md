# Binary two-sided cancellation and an endpoint product bound

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 and diameter two, nonedges with an odd count of even transports cannot be distributed arbitrarily sparsely. We derive a degree product constraint from two-sided cancellation. The argument permits row deletions, so the same estimate tests local submatrices of the host.

## 1   Objects and question

At each nonedge consider residual transports for its 3080 separated triples. Let e count even permutations and form the graph H by reducing e modulo two, with zeros on the host edges and diagonal. Write B for its undirected size. An odd table means that e is odd.

The host adjacency A has column weight 57 and any two columns overlap at most once. By Section 1 of Study 639 we have AHA equal to zero over the binary field. Study 651 used row spaces to estimate total size. We instead fix one H edge and ask how the degrees at its ends interact.

## 2   Rectangular version

Let T be a binary matrix whose columns are indexed by a finite set V. Its row set can differ from V. Each column contains at least g ones and two distinct columns overlap at most once. Let J be the adjacency of a simple graph with b edges on V satisfying

    T J T^t = 0

For an edge xy of J let k and l be the respective degrees. Using subscripts plus for positive parts, we claim

    (g+1-k)_+ (g+1-l)_+ + max(k,l) <= 2b

The factors come from different levels. First count rows of column y retaining a single hit on x. Then count the mass these rows must receive from other columns.

## 3   Kernel distance and visible rows

For a nonzero kernel word of T select one supported column. Every one in that column needs a second supported column in its row. No column can fill two different positions. Thus the support has at least g plus one elements. Symmetry is unnecessary.

Put M equal to TJ. Each transposed row of M belongs to the kernel of T. Among positions of column y, the other k minus one neighbors of x in J each occupy at most one. After their removal at least g plus one minus k remain. Each retained row has a one in column x of M.

## 4   Why mass is not charged twice

Each retained row is an exclusive sum of J rows including row y. Its weight is at least g plus one while y supplies only l. Thus the remaining rows have total weight at least the second factor. This uses subadditivity of Hamming weight and allows cancellation.

No other J row can occur in two retained rows, or its T column would meet y twice. The available mass is at most twice b minus l. This gives the bound with additive term l. Reversing the endpoints gives the maximum.

## 5   Substitution in the Moore graph

Set T to A and J to H. At most 449 odd tables preclude an edge with both degrees at most 28. Both factors would reach thirty and the product alone would be 900. Vertices above degree 28 thus form a cover. This step requires neither nonzero H nor any sign condition on swap corrections.

For example, at degree two and total size at most 400 the other endpoint must reach 46 when degrees are even. Long cycles of degree two pass row parity but fail here. The tables include both orientations for every even degree.

## 6   Scope

Lean checks distance accounting, summation over lists and the product deduction. The program tests position losses after row deletion on explicit graphs of degrees three and seven. Deriving two-sided cancellation from the host remains an input from Study 639.

## Incidence matrices after row deletion

Rows occupied by the first column alone in a pair.

      d    min    low   high   trials
      3      1      1      3      135
      3      2      2      3       90
      3      3      2      3       45
      7      1      4      7     8575
      7      2      4      7     7350
      7      3      4      7     6125
      7      4      4      7     4900
      7      5      5      7     3675
      7      6      5      7     2450
      7      7      6      7     1225

## Endpoint test at four hundred edges

Both orientations enter column three. The last column gives equal-degree cost.

      k  forced   min l  equal cost
      2      56      46      3138
      4      54      44      2920
      6      52      44      2710
      8      50      44      2508
     10      48      44      2314
     12      46      42      2128
     14      44      42      1950
     16      42      40      1780
     18      40      40      1618
     20      38      38      1464
     22      36      38      1318
     24      34      36      1180
     26      32      36      1050
     28      30      34       928
     30      28      32       814
     32      26      30       708
     34      24      28       610
     36      22      24       520
     38      20      20       438
     40      18      16       364
     42      16      12       298
     44      14       4       240
     46      12       2       190
     48      10       2       148
     50       8       2       114
     52       6       2        88
     54       4       2        70
     56       2       2        60

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P661.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S661
    theorem distance (g w : Nat) (a : g <= w-1) (p : 1 <= w) : g+1 <= w := by omega
    theorem visible (g k lost active : Nat)
        (total : g <= lost+active) (h : lost+1 <= k) :
        g+1-k <= active := by omega
    theorem localMass (a b d v : Nat)
        (h : d <= a+b) (hv : a <= v) : d-v <= b := by omega
    theorem foldBudget (xs : List Nat) (c : Nat)
        (h : forall  x  in  xs, c <= x) : xs.length * c <= xs.sum := by
      induction xs with
      | nil => simp
      | cons x xs ih =>
        have a := h x (by simp)
        have b := ih fun y hy => h y (by simp [hy])
        simp only [List.length_cons,List.sum_cons,Nat.add_mul,Nat.one_mul]
        omega
    theorem product (g k l b active mass : Nat)
        (a : g+1-k <= active)
        (h : active * (g+1-l) <= mass)
        (j : mass + l <= 2*b) :
        (g+1-k)*(g+1-l) + l <= 2*b := by
      have e := Nat.mul_le_mul_right (g+1-l) a
      omega
    theorem lowPair (k l b : Nat) (a : k <= 28) (c : l <= 28)
        (cap : b <= 449) (test : (58-k)*(58-l)+l <= 2*b) : False := by
      have t := Nat.mul_le_mul (show 30 <= 58-k by omega) (show 30 <= 58-l by 
        omega)
      omega
    #print axioms distance
    #print axioms visible
    #print axioms localMass
    #print axioms foldBudget
    #print axioms product
    #print axioms lowPair
    end S661

