# 方向图的二层邻域与互不相交的外部行

Zijia Zhang · 2026-12-29 · 未经同行评审，ChatGPT 协助研究、写作与形式化。

奇表覆盖以外仍可能留下方向边。我们证明围绕一名最小度点，可把每个保留行的其他贡献全部移出二层邻域，同时这些贡献彼此不交。若覆盖至多二十七点且方向图对称，外部有边就需要至少870张奇表。

## 1　两种边的作用

令 H 为奇表图，B 为边数，A 为57度摩尔图邻接，D 为二元 AH 在原图边上的限制。设 D 对称，W 覆盖 H，大小 w，L 为补集。在 L 上保留方向图 J。若 xy 是 J 边，则 H 有一条从 x 到 W 的边，以 y 为唯一共同邻点，反向也一样。

因此每个活动点本身邻接 W，其 J 邻点还各需一个不同的 W 邻点，不能与它自己的重复。度数至多 w 减一，所有度数之和至多 B。

## 2　不会相消的行

保留既不在 W 也不邻接 W 的行，取活动列得到 T。第678篇利用下式得到矩形消去。每列删掉的原邻点若在 W 则按自身收费，若邻接 W 则按共同邻点收费。相邻的两点没有共同邻点，故至多损失 w 项。

    H+AH+HA=(I+A)D(I+A)       T J T^t=0       g=58-w

固定最小正度 d 的根 x。选取命中 x 的 g 减一行。行指标 z 没有 W 邻点，所以不在 J 活动集内。该行其他贡献列 v 与 x 在原图中经 z 相距二。它们不可能与 x 有 J 边，也不可能有共同 J 邻点，否则将出现第二个共同原邻点。

根行的每一个一因而在 TJ 中保留。核距离给出其他贡献列的度数之和至少 g 减 d。不同 z 的贡献列不交，否则 x 与某列交两次。

## 3　与二层树相加

J 是原图子图。根、第一层和第二层共有至少一加 d 的平方个点，各点度至少 d。刚才证明的排斥使得两项可以直接相加。

    B >= sum deg_J >= (g-1)(g-d) + (1+d^2)d

当 w 至多27，取 g 为31及 d 从一到26，最低870，在 d 为三时达到。对于 w 等于28，取 d 为三得813，未足以处理820。

## 4　复核

Lean 对一般权重证明分组之和的下界，并检查二十七点时的极小值。正文证明分组的不交性、度数来源和二元投影。附表分别列出两类资源的数值。

## 核心与其外各行的代价

覆盖上限为19，末列为辅助图边数的整数下界。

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

## 核心与其外各行的代价

覆盖上限为24，末列为辅助图边数的整数下界。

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

## 核心与其外各行的代价

覆盖上限为27，末列为辅助图边数的整数下界。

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

## 核心与其外各行的代价

覆盖上限为28，末列为辅助图边数的整数下界。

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

## 形式化附录   定义与证明

使用 ASCII 转写，仅供阅读。精确语法及可运行证明保存在同篇的 Lean 源码中。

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

