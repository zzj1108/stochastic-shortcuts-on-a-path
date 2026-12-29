# A common vertex cover for odd tables and their directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Assume a positive count of at most 462 odd tables. At most 28 vertices have odd-table degree at least 30. They cover both the odd tables and all host edges produced by local parities. This shared cover reduces a rectangular cancellation question to recovering a small square matrix.

## 1   Size of the cover

Use H,A,B as in Study 661 on a host of parameters (3250,57,0,1). Positive H degrees are even. For nonzero H its active support size s is at least 58 by the shortened kernel argument of Study 651.

If both degrees are at most 28, the cost of Study 661 is at least thirty squared plus 28, namely 928, exceeding twice B. Hence the set W of degrees at least 30 covers H. Write w for its size. Every other active vertex has weight at least two, so

    30w + 2(s-w) <= 2B <= 924       w <= 28

## 2   Host direction edges

Set D on host edges ij to the corresponding entry of AH and zero elsewhere. This is the direction matrix of Study 655 since actual copies contribute even degrees in each neighborhood. The cut argument of Section 2 of Study 660 applies directly to B. Each undirected H pair toggles at most two cut edges. A nontrivial cut needs at least 1425 odd tables, so D is symmetric.

Put L equal to the complement of W. Let J be D induced on L, with h edges. Each orientation ij of a J edge needs an H pair at j with center i. Its other endpoint must be in W. The reverse orientation needs another pair. Each crossing H edge specifies its outer endpoint and center uniquely and cannot be charged twice.

    2h <= edges_H(W,L) <= min(B,924-30w)

## 3   The product test survives deletion

Take Z to be vertices outside W with no neighbor in W. With F equal to I plus A, Study 655 gives the next identity. Its left side vanishes on Z times Z since H has no edges within L and host neighbors of Z all lie in L.

    H + AH + HA = F D F

Every nonisolated J vertex meets W since a direction needs an endpoint there. Thus on rows Z and active columns of J we may replace F by A. Denote the restriction by T. We obtain TJ times T transpose equal to zero, omitting isolated coordinates.

Each active column i loses at most one position to each member of W, either the member if adjacent or the unique center otherwise. Column weights reach 57 minus w. Each J neighbor j of i needs a W neighbor by the reverse mark, necessarily nonadjacent to i. Distinct j require distinct choices by square exclusion. Thus J degrees are at most w minus one.

## 4   Two constraints on minimum degree

For positive h take a vertex of minimum positive degree d and a neighbor of degree l. Study 661 gives the next inequality, using that the cost decreases with l up to w minus one.

    2h >= (58-w-d)(59-2w) + w-1

On the other hand J has girth at least five. Two layers at a minimum-degree root contain at least one plus d squared active vertices. Hence

    2h >= d(1+d^2)

For w through 19 the first estimate with d at most w minus one exceeds the cap of Section 2. At 19 it gives 459 against 354. For w at least 20 and d at least seven the second reaches 350 against a cap of 324. Degrees one through six are checked by the finite certificate.

## 5   Verification and conclusion

Every range is contradictory, so W covers both graphs. This remains a necessary condition under a small-size hypothesis. Lean checks charging, the low-degree range and the large-degree floor. The program independently minimizes both costs over the actual degree ranges. Matrix restriction and uniqueness of incidences are proved above.

## Two costs of an uncovered direction

For each cover size minimize the necessary budget over the minimum degree.

       w    cap   need    d    prod    gap
       2    462   3026     1    3026   2564
       3    462   2811     2    2811   2349
       4    462   2604     3    2604   2142
       5    462   2405     4    2405   1943
       6    462   2214     5    2214   1752
       7    462   2031     6    2031   1569
       8    462   1856     7    1856   1394
       9    462   1689     8    1689   1227
      10    462   1530     9    1530   1068
      11    462   1379    10    1379    917
      12    462   1271    10    1271    809
      13    462   1167    10    1167    705
      14    462   1067    10    1067    605
      15    462   1000     9    1000    538
      16    444    906     9     906    462
      17    414    816     9     816    402
      18    384    738     9     730    354
      19    354    669     8     669    315
      20    324    589     8     589    265
      21    294    520     8     513    226
      22    264    456     7     456    192
      23    234    386     7     386    152
      24    204    331     6     331    127
      25    174    267     6     267     93
      26    144    214     5     214     70
      27    114    156     5     156     42
      28     84    105     4     105     21

## Partners of light endpoints

A last entry above 924 rules out a partner of degree 28.

       k     min     cost28
       2      44       1708
       4      42       1648
       6      42       1588
       8      42       1528
      10      40       1468
      12      40       1408
      14      38       1348
      16      38       1288
      18      36       1228
      20      36       1168
      22      34       1108
      24      32       1048
      26      32        988
      28      30        928

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P662.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S662
    def sqCost (w d : Nat) := (58-w-d)*(59-2*w)+(w-1)
    def excess (w : Nat) := 924-30*w
    def test (w d : Nat) :=
      decide (excess w < sqCost w d  \/  excess w < d*(1+d*d))
    theorem rangeCheck : forall  i : Fin 28, forall  j : Fin 6,
        test (i.val+1) (j.val+1) = true := by decide +kernel
    theorem highMin (d : Nat) (h : d >= 7) :
        350 <= d*(1+d*d) := by
      have a := Nat.mul_le_mul h h
      exact Nat.mul_le_mul h (Nat.add_le_add_left a 1)
    theorem bigBudget : forall  i : Fin 19, min 462 (excess (i.val+1)) <
        sqCost (i.val+1) i.val := by decide +kernel
    theorem lowCover (k l b : Nat) (x : k <= 28) (y : l <= 28)
        (bound : b <= 462) (test1 : (58-k)*(58-l)+l <= 2*b) : False := by
      have a := Nat.mul_le_mul_right (58-l) (show 30 <= 58-k by omega)
      omega
    theorem sizeCover (w b s : Nat) (a : 30*w+s <= 2*b)
        (j : 116 <= 2*w+s) (h : b <= 462) : w <= 28 := by omega
    theorem angles (h b w s : Nat) (a : 2*h <= s)
        (j : 30*w+s <= 2*b) (c : b <= 462) : 2*h <= 924-30*w := by omega
    theorem packing (d z q : Nat) (x : 1+d*d <= z)
        (y : d*z <= q) : d*(1+d*d) <= q := Nat.le_trans (Nat.mul_le_mul_left d x) y
    #print axioms rangeCheck
    #print axioms highMin
    #print axioms bigBudget
    #print axioms lowCover
    #print axioms sizeCover
    #print axioms angles
    #print axioms packing
    end S662

