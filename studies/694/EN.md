# Two layers in the direction graph and disjoint exterior rows

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Direction edges can remain outside an odd-table cover. Around a minimum-degree vertex all other contributors at retained rows lie outside its two-layer neighbourhood. They are also disjoint across rows. With a cover of at most 27 and symmetric directions, any surviving edge requires at least 870 odd tables.

## 1   Two roles for edges

Let H be the odd-table graph with B edges, A degree-57 Moore adjacency and D the restriction of binary AH to host edges. Assume D symmetric. Let W cover H with size w and complement L. Retain the direction graph J on L. A J edge xy requires an H edge from x to W with y as unique common neighbour, and likewise in reverse.

Thus each active vertex meets W and each J neighbour needs a different W neighbour, distinct also from the root's own. Degree is at most w minus one and total degree is at most B.

## 2   Rows that never cancel

Retain rows outside W with no neighbour in W and take active columns to form T. Study 678 obtains rectangular annihilation from the identity below. Lost host neighbours in W charge themselves, others charge a shared neighbour relation to W. Adjacent vertices have no common neighbour, so at most w entries are lost.

    H+AH+HA=(I+A)D(I+A)       T J T^t=0       g=58-w

Fix a root x of minimum positive degree d and select g minus one rows hitting x. A row index z has no W neighbour and is inactive in J. Each other contributor v is at host distance two from x via z. It cannot be J-adjacent to x or share a J neighbour with it, since the latter would be a second common host neighbour.

Every one of the root row thus survives in TJ. Kernel distance requires total degree at least g minus d among the other contributors. Distinct z use disjoint columns since two columns meet at most once.

## 3   Adding the two-layer tree

J is a host subgraph. Its root and first two layers have at least one plus d squared vertices, all of degree at least d. The exclusion just proved permits addition.

    B >= sum deg_J >= (g-1)(g-d) + (1+d^2)d

For w at most 27 use g equal to 31 and d from one to 26. The minimum 870 occurs at three. For w equal to 28, degree three gives 813, insufficient for 820.

## 4   Verification

Lean proves a grouped-sum bound for general weights and checks the 27-point minimum. Disjointness, degree sources and the binary projection are proved in the text. Tables separate the two resources.

## Core and exterior row costs

Cover bound 19. The last column bounds the auxiliary edge count.

       d      core     extra     total    edges
       1         2      1444      1446      723
       2        10      1406      1416      708
       3        30      1368      1398      699
       4        68      1330      1398      699
       5       130      1292      1422      711
       6       222      1254      1476      738
       7       350      1216      1566      783
       8       520      1178      1698      849
       9       738      1140      1878      939
      10      1010      1102      2112     1056
      11      1342      1064      2406     1203
      12      1740      1026      2766     1383
      13      2210       988      3198     1599
      14      2758       950      3708     1854
      15      3390       912      4302     2151
      16      4112       874      4986     2493
      17      4930       836      5766     2883
      18      5850       798      6648     3324

## Core and exterior row costs

Cover bound 24. The last column bounds the auxiliary edge count.

       d      core     extra     total    edges
       1         2      1089      1091      546
       2        10      1056      1066      533
       3        30      1023      1053      527
       4        68       990      1058      529
       5       130       957      1087      544
       6       222       924      1146      573
       7       350       891      1241      621
       8       520       858      1378      689
       9       738       825      1563      782
      10      1010       792      1802      901
      11      1342       759      2101     1051
      12      1740       726      2466     1233
      13      2210       693      2903     1452
      14      2758       660      3418     1709
      15      3390       627      4017     2009
      16      4112       594      4706     2353
      17      4930       561      5491     2746
      18      5850       528      6378     3189
      19      6878       495      7373     3687
      20      8020       462      8482     4241
      21      9282       429      9711     4856
      22     10670       396     11066     5533
      23     12190       363     12553     6277

## Core and exterior row costs

Cover bound 27. The last column bounds the auxiliary edge count.

       d      core     extra     total    edges
       1         2       900       902      451
       2        10       870       880      440
       3        30       840       870      435
       4        68       810       878      439
       5       130       780       910      455
       6       222       750       972      486
       7       350       720      1070      535
       8       520       690      1210      605
       9       738       660      1398      699
      10      1010       630      1640      820
      11      1342       600      1942      971
      12      1740       570      2310     1155
      13      2210       540      2750     1375
      14      2758       510      3268     1634
      15      3390       480      3870     1935
      16      4112       450      4562     2281
      17      4930       420      5350     2675
      18      5850       390      6240     3120
      19      6878       360      7238     3619
      20      8020       330      8350     4175
      21      9282       300      9582     4791
      22     10670       270     10940     5470
      23     12190       240     12430     6215
      24     13848       210     14058     7029
      25     15650       180     15830     7915
      26     17602       150     17752     8876

## Core and exterior row costs

Cover bound 28. The last column bounds the auxiliary edge count.

       d      core     extra     total    edges
       1         2       841       843      422
       2        10       812       822      411
       3        30       783       813      407
       4        68       754       822      411
       5       130       725       855      428
       6       222       696       918      459
       7       350       667      1017      509
       8       520       638      1158      579
       9       738       609      1347      674
      10      1010       580      1590      795
      11      1342       551      1893      947
      12      1740       522      2262     1131
      13      2210       493      2703     1352
      14      2758       464      3222     1611
      15      3390       435      3825     1913
      16      4112       406      4518     2259
      17      4930       377      5307     2654
      18      5850       348      6198     3099
      19      6878       319      7197     3599
      20      8020       290      8310     4155
      21      9282       261      9543     4772
      22     10670       232     10902     5451
      23     12190       203     12393     6197
      24     13848       174     14022     7011
      25     15650       145     15795     7898
      26     17602       116     17718     8859
      27     19710        87     19797     9899

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P694.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S694
    theorem appendSum (a b : List Nat) : (a++b).sum = a.sum+b.sum := by
      induction a with
      | nil => simp
      | cons x t ih => simp [ih, Nat.add_assoc]
    def weight (f : Nat  ->  Nat) (xs : List Nat) := (xs.map f).sum
    theorem flatten (f : Nat  ->  Nat) (sets : List (List Nat)) (n : Nat)
        (p : forall  s  in  sets, n <= weight f s) : sets.length*n <= weight f 
        sets.flatten := by
      induction sets with
      | nil => simp [weight]
      | cons a t ih =>
        have x := p a (by simp)
        have y := ih (fun s h => p s (by simp [h]))
        simp only [weight,List.flatten_cons,List.map_append,appendSum,
          List.length_cons,Nat.succ_mul] at x y |-
        omega
    theorem layer (f : Nat  ->  Nat) (s : List Nat) (d : Nat)
        (h : forall  x  in  s, d <= f x) : s.length*d <= weight f s := by
      induction s with
      | nil => simp [weight]
      | cons x t ih =>
        have a := h x (by simp)
        have b := ih (fun y m => h y (by simp [m]))
        simp only 
        [weight,List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul] at b |-
        omega
    theorem disjointBudget (f : Nat  ->  Nat) (sets : List (List Nat))
        (core : List Nat) (a b c l total : Nat)
        (p : forall  s  in  sets, a <= weight f s) (q : forall  x  in  core, b <= f
         x)
        (r : c <= sets.length) (s : l <= core.length)
        (t : weight f (core ++ sets.flatten) <= total) :
        c*a+l*b <= total := by
      have u := Nat.le_trans (Nat.mul_le_mul_right a r) (flatten f sets a p)
      have v := Nat.le_trans (Nat.mul_le_mul_right b s) (layer f core b q)
      simp only [weight,List.map_append,appendSum] at u v t
      omega
    theorem scan : forall  d : Fin 27, 0 < d.val  -> 
        870 <= 30*(31-d.val)+(1+d.val^2)*d.val := by decide +kernel
    #print axioms appendSum
    #print axioms flatten
    #print axioms layer
    #print axioms disjointBudget
    #print axioms scan
    end S694

