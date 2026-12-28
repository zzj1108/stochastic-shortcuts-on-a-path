# The optimal linear penalty for odd triples on 57 points

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Study 625 reduced part of the Petersen problem to a graph H on 57 vertices. Let r count edges and f count unordered triples inducing an even number of edges. We determine the smallest real c for which the following holds for every simple graph on 57 vertices.

    r + c f >= 784          c = 271 / 6859

The proof imposes no Moore graph origin on H. Optimality concerns this wider class. The certificate consists of an integer potential used inductively in Lean, checked independently over all 614154 integer partitions.

## 1   Complement and necessity

Let G be the complement with q edges and t triangles. Each triple contains three pairs, so f counts triples of G with one or three edges. In particular it is at least t. A sufficient inequality is

    6859 q - 271 t <= 6859*812

A complete bipartite graph with parts 28 and 29 has 812 edges, no triangles and no single-edge triples. A complete tripartite graph with equal parts of size 19 has 1083 edges and 6859 triangles, again with no single-edge triples. The second example requires c at least 271 divided by 6859.

## 2   Why complete multipartite graphs suffice

Give vertex x the score 6859 times its degree less 271 times the number of edges in its neighbourhood. This collects all terms of the objective involving x. Choose a maximizer and among all maximizers maximize the number of pairs with equal open neighbourhoods.

For nonadjacent x and y replace the neighbourhood of x by that of y. The objective changes by the score of y less that of x, as no edge or triangle uses both. Reversing the roles is possible, so nonadjacent scores agree.

Equality of open neighbourhoods partitions the vertices into independent classes. If two distinct classes are nonadjacent, copy the neighbourhood of the second to the entire first class. Each term uses at most one vertex in their union, preserving the objective. No other class splits, since its members have identical adjacency to the second class. Merging increases the equal-neighbourhood pairs, a contradiction.

A complete multipartite maximizer therefore exists. This argument guarantees existence of such a maximizer. Uniqueness statements about partitions below apply only to complete multipartite graphs.

## 3   Charging triangles to the last two parts

Order the parts arbitrarily. With s vertices left, remove a as one part. Between this part and later ones are a times the quantity s minus a edges. Each such edge forms a triangle with each previously removed vertex.

The three vertices of a triangle occupy different parts. It is counted exactly when its second part is removed. The step depends only on s and a and forgets the shape of the prefix. Write V for the maximum tail score.

    w(s,a) = (6859-271(57-s)) a(s-a)
    V(0) = 0        V(s) = max { w(s,a)+V(s-a) : 1 <= a <= s }

For example with 38 left and parts 19 and 19, every edge incurs the cost of 19 earlier vertices. At 19 remaining the edge coefficient is negative and a single part incurs no further cost.

## 4   Verifying the certificate

Appendix A gives all V. Checking V(0) and that every transition is bounded above by the current entry makes the inequalities telescope along any partition. Lean proves this for a broader inductive relation also admitting zero steps, whose contribution is zero.

    V(57) = 5569508 = 6859*812

The independent program generates unordered partitions by decreasing largest part and uses sums of squares and cubes for edges and triangles. Only the two partitions given earlier have zero slack. Appendix B records the 57 smallest distinct slacks. Appendix C expands four states for hand checking.

    2q = 57^2 - sum a^2         6t = 57^3 - 171 sum a^2 + 2 sum a^3

## 5   Return to Petersen counts

In the hypothetical degree-57 Moore graph, put an edge of H at each neighbour pair with odd even-cell count. The revised Study 621 identifies f with the number of even concurrent transports at the centre. Use D, F and P from Study 625 for exceptional separated triples, even concurrent triples and Petersen copies respectively.

Sum over centres and apply the cost inequality of Study 625 to obtain the bound. With D zero, even F as large as 64489785 still forces positivity. Vanishing D is unproved and neither equality partition is claimed realizable by actual matchings.

    205770P + 20577D + 271F >= 17476732000

Lean covers the potential table, bounds for arbitrary finite transition chains and consequences of the stated count relations. The cloning argument, combinatorial score and transport construction are written proofs.

## A   Optimal potential

Remaining size, coefficient, potential, and every maximizing first part.

      s   coef      value    first
      1  -8317          0    1
      2  -8046          0    2
      3  -7775          0    3
      4  -7504          0    4
      5  -7233          0    5
      6  -6962          0    6
      7  -6691          0    7
      8  -6420          0    8
      9  -6149          0    9
     10  -5878          0    10
     11  -5607          0    11
     12  -5336          0    12
     13  -5065          0    13
     14  -4794          0    14
     15  -4523          0    15
     16  -4252          0    16
     17  -3981          0    17
     18  -3710          0    18
     19  -3439          0    19
     20  -3168          0    20
     21  -2897          0    21
     22  -2626          0    22
     23  -2355          0    23
     24  -2084          0    24
     25  -1813          0    25
     26  -1542          0    26
     27  -1271          0    27
     28  -1000          0    28
     29   -729          0    29
     30   -458          0    30
     31   -187          0    31
     32     84      21504    16
     33    355      96560    16,17
     34    626     180914    17
     35    897     274482    17,18
     36   1168     378432    18
     37   1439     492138    18,19
     38   1710     617310    19
     39   1981     752780    19,20
     40   2252     900800    20
     41   2523    1059660    20,21
     42   2794    1232154    21
     43   3065    1416030    21,22
     44   3336    1614624    22
     45   3607    1825142    22,23
     46   3878    2051462    23
     47   4149    2290248    23,24
     48   4420    2545920    24
     49   4691    2814600    24,25
     50   4962    3101250    25
     51   5233    3401450    25,26
     52   5504    3720704    26
     53   5775    4054050    26,27
     54   6046    4407534    27
     55   6317    4775652    27,28
     56   6588    5164992    28
     57   6859    5569508    19,28,29

## B   Smallest slacks

The 57 smallest distinct slacks with one partition and multiplicity of the slack.

       slack    q      T count   multiplicity x size
           0  812      0     2   1x29 1x28
        1710 1082   6840     1   1x20 1x19 1x18
        4588 1080   6800     1   2x20 1x17
        5672 1080   6804     1   1x21 2x18
        6840 1079   6783     1   1x21 1x19 1x17
       10344 1076   6720     1   1x21 1x20 1x16
       13596 1076   6732     1   1x22 1x18 1x17
       13718  810      0     1   1x30 1x27
       15390 1074   6688     1   1x22 1x19 1x16
       16184 1071   6615     1   2x21 1x15
       18978 1070   6600     1   1x22 1x20 1x15
       20412  840    784     1   2x28 1x1
       24360 1064   6468     1   1x22 1x21 1x14
       24856 1071   6647     1   1x23 2x17
       25482 1070   6624     1   1x23 1x18 1x16
       27000  839    783     1   1x29 1x27 1x1
       27360 1067   6555     1   1x23 1x19 1x15
       30490 1062   6440     1   1x23 1x20 1x14
       31536 1056   6292     1   2x22 1x13
       34872 1055   6279     1   1x23 1x21 1x13
       39366  866   1512     1   1x28 1x27 1x2
       40506 1046   6072     1   1x23 1x22 1x12
       40620 1064   6528     1   1x24 1x17 1x16
       41154  806      0     1   1x31 1x26
       41330 1062   6480     1   1x24 1x18 1x15
       42750 1058   6384     1   1x24 1x19 1x14
       44880 1052   6240     1   1x24 1x20 1x13
       46764  836    780     1   1x30 1x26 1x1
       47392 1035   5819     1   2x23 1x11
       47412  867   1567     1   1x28 1x27 2x1
       47720 1044   6048     1   1x24 1x21 1x12
       50816  891   2187     1   2x27 1x3
       51270 1034   5808     1   1x24 1x22 1x11
       52000  864   1508     1   1x29 1x26 1x2
       55530 1022   5520     1   1x24 1x23 1x10
       56862  890   2184     1   1x28 1x26 1x3
       60046  865   1563     1   1x29 1x26 2x1
       60500 1008   5184     1   2x24 1x9
       60804 1056   6400     1   1x25 2x16
       60888 1055   6375     1   1x25 1x17 1x15
       61140 1052   6300     1   1x25 1x18 1x14
       61350  914   2808     1   1x27 1x26 1x4
       61560 1047   6175     1   1x25 1x19 1x13
       61902 1101   7543     1   2x19 1x18 1x1
       62148 1040   6000     1   1x25 1x20 1x12
       62904 1031   5775     1   1x25 1x21 1x11
       63612 1100   7524     1   1x20 2x18 1x1
       63828 1020   5500     1   1x25 1x22 1x10
       64780 1099   7503     1   1x20 1x19 1x17 1x1
       64920 1007   5175     1   1x25 1x23 1x9
       65464  936   3380     1   2x26 1x5
       66180  992   4800     1   1x25 1x24 1x8
       66366  893   2295     1   2x27 1x2 1x1
       67608  975   4375     1   2x25 1x7
       68284 1096   7440     1   2x20 1x16 1x1
       68742 1097   7467     1   1x21 1x18 1x17 1x1
       69204  956   3900     1   1x26 1x25 1x6

## C   Transitions    s = 33

Audit every first part. Zero slack indicates an optimal transition.

      a       tail       gain      slack
      1      21504      11360      63696
      2          0      22010      74550
      3          0      31950      64610
      4          0      41180      55380
      5          0      49700      46860
      6          0      57510      39050
      7          0      64610      31950
      8          0      71000      25560
      9          0      76680      19880
     10          0      81650      14910
     11          0      85910      10650
     12          0      89460       7100
     13          0      92300       4260
     14          0      94430       2130
     15          0      95850        710
     16          0      96560          0
     17          0      96560          0
     18          0      95850        710
     19          0      94430       2130
     20          0      92300       4260
     21          0      89460       7100
     22          0      85910      10650
     23          0      81650      14910
     24          0      76680      19880
     25          0      71000      25560
     26          0      64610      31950
     27          0      57510      39050
     28          0      49700      46860
     29          0      41180      55380
     30          0      31950      64610
     31          0      22010      74550
     32          0      11360      85200
     33          0          0      96560

## C   Transitions    s = 38

Audit every first part. Zero slack indicates an optimal transition.

      a       tail       gain      slack
      1     492138      63270      61902
      2     378432     123120     115758
      3     274482     179550     163278
      4     180914     232560     203836
      5      96560     282150     238600
      6      21504     328320     267486
      7          0     371070     246240
      8          0     410400     206910
      9          0     446310     171000
     10          0     478800     138510
     11          0     507870     109440
     12          0     533520      83790
     13          0     555750      61560
     14          0     574560      42750
     15          0     589950      27360
     16          0     601920      15390
     17          0     610470       6840
     18          0     615600       1710
     19          0     617310          0
     20          0     615600       1710
     21          0     610470       6840
     22          0     601920      15390
     23          0     589950      27360
     24          0     574560      42750
     25          0     555750      61560
     26          0     533520      83790
     27          0     507870     109440
     28          0     478800     138510
     29          0     446310     171000
     30          0     410400     206910
     31          0     371070     246240
     32          0     328320     288990
     33          0     282150     335160
     34          0     232560     384750
     35          0     179550     437760
     36          0     123120     494190
     37          0      63270     554040
     38          0          0     617310

## C   Transitions    s = 47

Audit every first part. Zero slack indicates an optimal transition.

      a       tail       gain      slack
      1    2051462     190854      47932
      2    1825142     373410      91696
      3    1614624     547668     127956
      4    1416030     713628     160590
      5    1232154     871290     186804
      6    1059660    1020654     209934
      7     900800    1161720     227728
      8     752780    1294488     242980
      9     617310    1418958     253980
     10     492138    1535130     262980
     11     378432    1643004     268812
     12     274482    1742580     273186
     13     180914    1833858     275476
     14      96560    1916838     276850
     15      21504    1991520     277224
     16          0    2057904     232344
     17          0    2115990     174258
     18          0    2165778     124470
     19          0    2207268      82980
     20          0    2240460      49788
     21          0    2265354      24894
     22          0    2281950       8298
     23          0    2290248          0
     24          0    2290248          0
     25          0    2281950       8298
     26          0    2265354      24894
     27          0    2240460      49788
     28          0    2207268      82980
     29          0    2165778     124470
     30          0    2115990     174258
     31          0    2057904     232344
     32          0    1991520     298728
     33          0    1916838     373410
     34          0    1833858     456390
     35          0    1742580     547668
     36          0    1643004     647244
     37          0    1535130     755118
     38          0    1418958     871290
     39          0    1294488     995760
     40          0    1161720    1128528
     41          0    1020654    1269594
     42          0     871290    1418958
     43          0     713628    1576620
     44          0     547668    1742580
     45          0     373410    1916838
     46          0     190854    2099394
     47          0          0    2290248

## C   Transitions    s = 57

Audit every first part. Zero slack indicates an optimal transition.

      a       tail       gain      slack
      1    5164992     384104      20412
      2    4775652     754490      39366
      3    4407534    1111158      50816
      4    4054050    1454108      61350
      5    3720704    1783340      65464
      6    3401450    2098854      69204
      7    3101250    2400650      67608
      8    2814600    2688728      66180
      9    2545920    2963088      60500
     10    2290248    3223730      55530
     11    2051462    3470654      47392
     12    1825142    3703860      40506
     13    1614624    3923348      31536
     14    1416030    4129118      24360
     15    1232154    4321170      16184
     16    1059660    4499504      10344
     17     900800    4664120       4588
     18     752780    4815018       1710
     19     617310    4952198          0
     20     492138    5075660       1710
     21     378432    5185404       5672
     22     274482    5281430      13596
     23     180914    5363738      24856
     24      96560    5432328      40620
     25      21504    5487200      60804
     26          0    5528354      41154
     27          0    5555790      13718
     28          0    5569508          0
     29          0    5569508          0
     30          0    5555790      13718
     31          0    5528354      41154
     32          0    5487200      82308
     33          0    5432328     137180
     34          0    5363738     205770
     35          0    5281430     288078
     36          0    5185404     384104
     37          0    5075660     493848
     38          0    4952198     617310
     39          0    4815018     754490
     40          0    4664120     905388
     41          0    4499504    1070004
     42          0    4321170    1248338
     43          0    4129118    1440390
     44          0    3923348    1646160
     45          0    3703860    1865648
     46          0    3470654    2098854
     47          0    3223730    2345778
     48          0    2963088    2606420
     49          0    2688728    2880780
     50          0    2400650    3168858
     51          0    2098854    3470654
     52          0    1783340    3786168
     53          0    1454108    4115400
     54          0    1111158    4458350
     55          0     754490    4815018
     56          0     384104    5185404
     57          0          0    5569508

