# Recovering parity by row groups and the 822 odd-table bound

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Assume a Moore graph of degree 57 and diameter two. Its odd-table count B, if positive, is at least 822. We form disjoint groups in an auxiliary graph and price them again using original odd-table degrees. Rounding just the final sum to an even integer would lose the conclusion.

## 1   From one cover to a common cover

Suppose B is positive and at most 820. Study 693 gives an odd-table cover W of size at most 28. By Study 660 a nonzero cut witnessing asymmetry of the direction matrix D costs at least 1425 odd tables. Thus D is symmetric here. Write L for the complement and J for the principal block of D on L.

If J is empty, W covers both H and D. The 29-vertex common-cover theorem of Study 665 forces H empty. Thus J has a minimum positive degree d and it lies between one and 27.

## 2   Even weights from the original odd tables

For each x in L let c(x) be its H degree. Since W is a cover, each crossing H edge is counted once in L and internal edges are omitted. By Studies 651 and 694,

    c(x) >= deg_J(x)      c(x) = 0 mod 2      sum_L c(x) <= B

The J degrees need not be even. Write E for rounding up to an even integer. Each of at least one plus d squared tree vertices from Study 694 costs at least E(d). Select 29 retained rows hitting the root. Other contributors in each row have J degree sum at least 30 minus d.

Each group has even total c and therefore costs at least E of 30 minus d. Groups are disjoint from each other and from the tree, permitting separate rounding.

    B >= 29 E(30-d) + (1+d^2) E(d)

## 3   The minimum and the direction of implication

Degree three formerly gave 813. Each of 29 groups and ten tree vertices gains one, giving 852. Degrees two and four give 812 plus 10 and 754 plus 68 respectively, both 822. All other degrees give more, contradicting the assumption.

Parity of B from Study 651 excludes 821. Equality at 822 need not admit the same 28-point cover because the cover proof used 820. The two minimizing degrees describe only equality in the local estimate.

## 4   Audit

Lean proves parity closure on lists and checks all minimum degrees and the final parity step. Covering, cuts, common-cover rigidity and disjoint grouping are inputs from the cited studies. Tables give sensitivity to adjacent distance parameters.

## Two rounding operations

Distance parameter 29. Separate the increments on row groups and individual tree vertices.

       d      raw     rows     tree     total
       1      786        0        2       788
       2      766       28        0       794
       3      758        0       10       768
       4      768       28        0       796
       5      802        0       26       828
       6      866       28        0       894
       7      966        0       50      1016
       8     1108       28        0      1136
       9     1298        0       82      1380
      10     1542       28        0      1570
      11     1846        0      122      1968
      12     2216       28        0      2244
      13     2658        0      170      2828
      14     3178       28        0      3206
      15     3782        0      226      4008
      16     4476       28        0      4504
      17     5266        0      290      5556
      18     6158       28        0      6186
      19     7158        0      362      7520
      20     8272       28        0      8300
      21     9506        0      442      9948
      22    10866       28        0     10894
      23    12358        0      530     12888
      24    13988       28        0     14016
      25    15762        0      626     16388
      26    17686       28        0     17714
      27    19766        0      730     20496
      28    22008       28        0     22036

## Two rounding operations

Distance parameter 30. Separate the increments on row groups and individual tree vertices.

       d      raw     rows     tree     total
       1      843       29        2       874
       2      822        0        0       822
       3      813       29       10       852
       4      822        0        0       822
       5      855       29       26       910
       6      918        0        0       918
       7     1017       29       50      1096
       8     1158        0        0      1158
       9     1347       29       82      1458
      10     1590        0        0      1590
      11     1893       29      122      2044
      12     2262        0        0      2262
      13     2703       29      170      2902
      14     3222        0        0      3222
      15     3825       29      226      4080
      16     4518        0        0      4518
      17     5307       29      290      5626
      18     6198        0        0      6198
      19     7197       29      362      7588
      20     8310        0        0      8310
      21     9543       29      442     10014
      22    10902        0        0     10902
      23    12393       29      530     12952
      24    14022        0        0     14022
      25    15795       29      626     16450
      26    17718        0        0     17718
      27    19797       29      730     20556

## Two rounding operations

Distance parameter 31. Separate the increments on row groups and individual tree vertices.

       d      raw     rows     tree     total
       1      902        0        2       904
       2      880       30        0       910
       3      870        0       10       880
       4      878       30        0       908
       5      910        0       26       936
       6      972       30        0      1002
       7     1070        0       50      1120
       8     1210       30        0      1240
       9     1398        0       82      1480
      10     1640       30        0      1670
      11     1942        0      122      2064
      12     2310       30        0      2340
      13     2750        0      170      2920
      14     3268       30        0      3298
      15     3870        0      226      4096
      16     4562       30        0      4592
      17     5350        0      290      5640
      18     6240       30        0      6270
      19     7238        0      362      7600
      20     8350       30        0      8380
      21     9582        0      442     10024
      22    10940       30        0     10970
      23    12430        0      530     12960
      24    14058       30        0     14088
      25    15830        0      626     16456
      26    17752       30        0     17782

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P695.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S695
    def evenUp (x : Nat) := 2*((x+1)/2)
    theorem rounding (x y : Nat) (h : x <= y) (q : y%2=0) :
        evenUp x <= y := by unfold evenUp; omega
    theorem blocks (xs : List Nat) (p : forall  x  in  xs, x%2 = 0) :
        xs.sum%2=0 := by
      induction xs with
      | nil => decide
      | cons a t ih =>
        have x := p a (by simp)
        have y := ih (fun j h => p j (by simp [h]))
        rw [List.sum_cons]
        omega
    def need (d : Nat) := 29*evenUp (30-d)+(1+d^2)*evenUp d
    theorem bound : forall  d : Fin 28, 0 < d.val  -> 
        822 <= need d.val  /\  (need d.val=822  ->  d.val=2  \/  d.val=4) := by 
        decide +kernel
    theorem positive (B : Nat) (nz : 0 < B) (par : B%2=0)
        (cover : 0 < B  ->  B <= 820  ->  exists  d, 0 < d  /\  d <= 27  /\  need d
         <= B) :
        822 <= B := by
      by_cases h : B <= 820
      * obtain <d,p,q,r> := cover nz h
        have x : 822 <= need d := (bound <d,by omega> p).1
        omega
      * omega
    #print axioms rounding
    #print axioms blocks
    #print axioms bound
    #print axioms positive
    end S695

