# A maximum-degree theorem independent of support length

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For a nonempty residual graph satisfying rectangular annihilation, if four times the edge count falls below the squared distance parameter, maximum degree exceeds half distance and obeys a linear lower bound. This treats short and long supports together and allows sequential deletions.

## 1   Hypotheses and statement

Over the binary field take a symmetric zero-diagonal matrix J representing a nonempty graph with t edges. Columns of T correspond to active vertices, weigh at least g minus one and meet pairwise at most once. Assume the identity below. Take g at least three and write L for maximum degree.

    T J T^t = 0
    4t < g^2  ==>  2L > g,    (g-2)L >= g(g-1)-2t

For odd tables in a degree-57 Moore graph after w deletions, Study 691 gives g equal to 58 minus w. The theorem supplies a next move only when a residual edge exists. An empty graph already gives a cover.

## 2   A square obstruction below half distance

Use a maximum-degree root in Study 691 and any one of its neighbours. That neighbour has degree at most L, so at most L minus one selected rows cancel. When twice L does not exceed g the local bound becomes

    2t >= gL+(g-L)(g-2L) = L^2+(g-L)^2
    4t >= g^2+(g-2L)^2

This contradicts strict sparsity. Strictness matters. For even g take T to be the unoriented edge-vertex incidence matrix of a complete graph on g points and J a balanced complete bipartite graph. T kills the all-ones word and J is the sum of its two outer products with a side indicator in the two orders. Annihilation holds at equality.

## 3   A line above half distance

Cancellation now costs L and a surviving row costs at least g minus L. Use the latter lower bound throughout. It remains valid as a signed relaxation when L exceeds g. Restoring the root degree gives

    2t >= L + (g-1)(g-L) = g(g-1)-(g-2)L

For g equal to 58 and t at most 820 the maximum is at least 30. At t at most 720 it is at least 34, improving the combined guarantee of 26 in Study 675.

## 4   Numerical boundaries

Lean derives both the strict half-distance and integer linear constraints from the cancellation budget. The tables minimize directly over cancellation counts, showing a change of minimizer at half distance. The equality model concerns the abstract rectangular theorem only.

## Crossing half distance

A positive margin permits entry into the sparse range.

      g    L   zero    cost   min t    margin
     58   21     20    1810     905      -256
     58   22     21    1780     890      -196
     58   23     22    1754     877      -144
     58   24     23    1732     866      -100
     58   25     24    1714     857       -64
     58   26     25    1700     850       -36
     58   27     26    1690     845       -16
     58   28     27    1684     842        -4
     58   29      0    1682     841         0
     58   30      0    1626     813       112
     58   31      0    1570     785       224
     58   32      0    1514     757       336
     58   33      0    1458     729       448
     58   34      0    1402     701       560
     58   35      0    1346     673       672
     58   36      0    1290     645       784
     58   37      0    1234     617       896
     58   56      0     170      85      3024
     58   57      0     114      57      3136
     58   58      0      58      29      3248
     58   59      0      59      30      3244

## Crossing half distance

A positive margin permits entry into the sparse range.

      g    L   zero    cost   min t    margin
     46   15     14    1186     593      -256
     46   16     15    1156     578      -196
     46   17     16    1130     565      -144
     46   18     17    1108     554      -100
     46   19     18    1090     545       -64
     46   20     19    1076     538       -36
     46   21     20    1066     533       -16
     46   22     21    1060     530        -4
     46   23      0    1058     529         0
     46   24      0    1014     507        88
     46   25      0     970     485       176
     46   26      0     926     463       264
     46   27      0     882     441       352
     46   28      0     838     419       440
     46   29      0     794     397       528
     46   30      0     750     375       616
     46   31      0     706     353       704
     46   44      0     134      67      1848
     46   45      0      90      45      1936
     46   46      0      46      23      2024
     46   47      0      47      24      2020

## Crossing half distance

A positive margin permits entry into the sparse range.

      g    L   zero    cost   min t    margin
     30    7      6     578     289      -256
     30    8      7     548     274      -196
     30    9      8     522     261      -144
     30   10      9     500     250      -100
     30   11     10     482     241       -64
     30   12     11     468     234       -36
     30   13     12     458     229       -16
     30   14     13     452     226        -4
     30   15      0     450     225         0
     30   16      0     422     211        56
     30   17      0     394     197       112
     30   18      0     366     183       168
     30   19      0     338     169       224
     30   20      0     310     155       280
     30   21      0     282     141       336
     30   22      0     254     127       392
     30   23      0     226     113       448
     30   28      0      86      43       728
     30   29      0      58      29       784
     30   30      0      30      15       840
     30   31      0      31      16       836

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P692.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S692
    def kBudget (g L a t : Nat) := a < L  /\  L + a*L+(g-1-a)*(g-L) <= 2*t
    theorem heavy (g L a t : Nat) (g0 : 2 <= g) (sa : a < g)
        (p : kBudget g L a t) (thin : 4*t < g*g) :
        g < 2*L  /\  g*(g-1) <= 2*t+(g-2)*L := by
      obtain <q,r> := p
      have e : g*(g-1) + g = g*g := by
        rw [<- Nat.mul_succ]; congr 1; omega
      have u : (g-2)*L+2*L=g*L := by rw [<- Nat.add_mul]; congr 1; omega
      by_cases h : 2*L <= g
      * have b := Nat.mul_le_mul_right (g-2*L) (show g-L <= g-1-a by omega)
        have z := congrArg (fun n : Nat => n*L) (show g=(a+1)+(g-1-a) by omega)
        simp only [Nat.add_mul,Nat.one_mul] at z
        rw [show g-L=L+(g-2*L) by omega, Nat.mul_add] at r
        have w := Nat.mul_le_mul_right (g-2*L) (show g <= 2*(g-L) by omega)
        rw [Nat.mul_sub, Nat.mul_left_comm g 2 L, Nat.mul_assoc] at w
        have y := Nat.mul_le_mul_left g h
        rw [Nat.mul_left_comm] at y
        omega
      * refine <by omega, ?_>
        have b := Nat.mul_le_mul_left a (show g-L <= L by omega)
        have v := congrArg (fun n : Nat => n*(g-L)) (show g-1=a+(g-1-a) by omega)
        simp only [Nat.add_mul] at v
        have w := Nat.mul_le_mul_left (g-1) (show g <= L+(g-L) by omega)
        rw [Nat.mul_add,Nat.mul_comm _ g] at w
        have y : (g-1)*L+L=g*L := by
          rw [<- Nat.succ_mul]; congr 1; omega
        omega
    #print axioms heavy
    end S692

