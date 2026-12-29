# The cost of vanishing rows after rectangular restriction

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a deletion process on odd tables, a kernel distance controls only nonzero sums. We give a budget for both vanishing and nonvanishing sums. A single partner bounds the number of cancellations. The size of the active support need not be known.

## 1   The surviving rectangle

Let A be the adjacency matrix of a hypothetical Moore graph of degree 57. Let H mark nonedges with odd even-transport count. Over the binary field AHA vanishes. Remove any w vertices W and retain the active principal block J of H with t edges. Restrict A to rows with no neighbour in W and active columns of J. Row indices may belong to W.

    g=58-w       T J T^t=0       wt(T_x) >= g-1

As in Study 675, lost positions are intersections with deleted columns. Each position of a column in a kernel word needs a different other column since pairs meet at most once. Thus a nonzero kernel word weighs at least g. Take g at least two.

## 2   Allocating degrees around one column

Fix a J edge xy with degrees k and l. Choose any g minus one positions of column x. For each such row z let R_z be the other columns hit there. These sets are disjoint. Let v_z be their respective sums of J degrees.

    k + sum_z v_z <= 2t

Row z of TJ is the exclusive sum of the root row and these other rows. If zero, the others cover every one in the root row, so v_z is at least k. Otherwise the sum is a kernel word, so v_z is at least g minus k. Cancellation cannot increase weight above total input weight.

## 3   A coordinate witnessing every cancellation

Write a for the zero count. Every cancellation needs a second one at coordinate y, supplied by a neighbour of y other than x. Distinct zero rows use distinct neighbours, giving the first restriction below.

    0 <= a <= min(l-1,g-1)
    2t >= k + a k + (g-1-a)(g-k)
    2k <= g  ==>  2t >= g k + max(g-l,0)(g-2k)

With a light root, cancellation is cheaper, so take the largest a. With a heavy root the cost increases with a and zero suffices. This distinction explains why one cannot simply charge a nonzero kernel word at every hit.

## 4   Checks and limits

At g equal to 58 and both degrees 20, nineteen cancellations are allowed and the minimum total degree is 1844. The product bound gives 1464. Equality also needs tight input costs on all the rows. These numbers give no existence result for the matrices.

Lean checks row costs by list induction and eliminates the zero count. The column intersections, coordinate injection and kernel distance are proved in the text. The appendix program separately enumerates all cancellation counts.

## Zero-row capacity and endpoint costs

Here the partner has root degree. The final column is the product estimate of Study 661.

       g    k  max0    min 2t     all on   product
      30    1     0       842        842       842
      30    2     1       788        814       786
      30    3     2       738        786       732
      30    4     3       692        758       680
      30    5     4       650        730       630
      30    6     5       612        702       582
      30    7     6       578        674       536
      30    8     7       548        646       492
      30    9     8       522        618       450
      30   10     9       500        590       410
      30   11    10       482        562       372
      30   12    11       468        534       336
      30   13    12       458        506       302
      30   14    13       452        478       270
      30   15    14       450        450       240

## Zero-row capacity and endpoint costs

Here the partner has root degree. The final column is the product estimate of Study 661.

       g    k  max0    min 2t     all on   product
      45    1     0      1937       1937      1937
      45    2     1      1853       1894      1851
      45    3     2      1773       1851      1767
      45    4     3      1697       1808      1685
      45    5     4      1625       1765      1605
      45    6     5      1557       1722      1527
      45    7     6      1493       1679      1451
      45    8     7      1433       1636      1377
      45    9     8      1377       1593      1305
      45   10     9      1325       1550      1235
      45   11    10      1277       1507      1167
      45   12    11      1233       1464      1101
      45   13    12      1193       1421      1037
      45   14    13      1157       1378       975
      45   15    14      1125       1335       915
      45   16    15      1097       1292       857
      45   17    16      1073       1249       801
      45   18    17      1053       1206       747
      45   19    18      1037       1163       695
      45   20    19      1025       1120       645
      45   21    20      1017       1077       597
      45   22    21      1013       1034       551

## Zero-row capacity and endpoint costs

Here the partner has root degree. The final column is the product estimate of Study 661.

       g    k  max0    min 2t     all on   product
      58    1     0      3250       3250      3250
      58    2     1      3140       3194      3138
      58    3     2      3034       3138      3028
      58    4     3      2932       3082      2920
      58    5     4      2834       3026      2814
      58    6     5      2740       2970      2710
      58    7     6      2650       2914      2608
      58    8     7      2564       2858      2508
      58    9     8      2482       2802      2410
      58   10     9      2404       2746      2314
      58   11    10      2330       2690      2220
      58   12    11      2260       2634      2128
      58   13    12      2194       2578      2038
      58   14    13      2132       2522      1950
      58   15    14      2074       2466      1864
      58   16    15      2020       2410      1780
      58   17    16      1970       2354      1698
      58   18    17      1924       2298      1618
      58   19    18      1882       2242      1540
      58   20    19      1844       2186      1464
      58   21    20      1810       2130      1390
      58   22    21      1780       2074      1318
      58   23    22      1754       2018      1248
      58   24    23      1732       1962      1180
      58   25    24      1714       1906      1114
      58   26    25      1700       1850      1050
      58   27    26      1690       1794       988
      58   28    27      1684       1738       928
      58   29    28      1682       1682       870

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P691.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S691
    def off : List (Bool  x  Nat)  ->  Nat
     | [] => 0
     | (b,_)::r => (if b then 0 else 1)+off r
    def cost : List (Bool  x  Nat)  ->  Nat
     | [] => 0
     | (_,v)::r => v+cost r
    def ok (g k : Nat) (p : Bool  x  Nat) := if p.1 then g <= k+p.2 else k <= p.2
    theorem charge (g k : Nat) (r : List (Bool  x  Nat))
        (a : forall  p  in  r, ok g k p) :
        off r <= r.length  /\  off r*k+(r.length-off r)*(g-k) <= cost r := by
      induction r with
      | nil => simp [off,cost]
      | cons x r ih =>
        have j := ih (fun p h => a p (by simp [h]))
        have b := a x (by simp)
        obtain <f,v> := x
        cases f <;> simp only [off,cost,ok,List.length_cons,Bool.false_eq_true,
          if_false,if_true,Nat.add_mul,Nat.one_mul] at b |-
        * rw [show r.length+1-(1+off r)=r.length-off r by omega]
          omega
        * rw [Nat.zero_add, show r.length+1-off r=r.length-off r+1 by omega, 
        Nat.add_mul,
            Nat.one_mul]
          omega
    theorem light (g k l a t : Nat) (s : a < g) (q : a < l)
        (p : 2*k <= g) (h : k+a*k+(g-1-a)*(g-k) <= 2*t) :
        g*k+(g-l)*(g-2*k) <= 2*t := by
      have m := Nat.mul_le_mul_right (g-2*k) (show g-l <= g-1-a by omega)
      have u : g=(a+1)+(g-1-a) := by omega
      have v : g-k=k+(g-2*k) := by omega
      rw [v,Nat.mul_add] at h
      have e := congrArg (fun n : Nat => n*k) u
      simp only [Nat.add_mul, Nat.one_mul] at e
      omega
    #print axioms charge
    #print axioms light
    end S691

