# Directed incidence of exceptional triples and reconstruction of pentagon signs

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

The exceptional separated triples of Study 625 recover a bit on every directed edge in addition to providing a total count. Petersen copies cancel individually in this recovery. We show that with all concurrent transports odd, recovery necessarily produces a nonempty even-degree subgraph. Thus a zero-exception simplification is unavailable in that case.

## 1   Six directed incidences per triple

In a hypothetical degree-57 diameter-two Moore graph X each nonedge has a unique centre. A separated triple is an independent triple with no common neighbour. Its three pair centres are distinct and external to the triple. Direct each centre towards both defining endpoints to obtain six incidences oriented out of alternate vertices of a hexagon.

Call the triple exceptional when its residual transport has an even number of even cycles of length at least four. Write D for the exception count. Add all exceptional incidences modulo two by directed edge to form K. Each triple sends two incidences at each centre and receives two at each original point. Thus every row and every column of K has even weight.

## 2   Cancellation of all Petersen copies

For uv in the neighbourhood of o let the edge bit of H be the parity of e, the number of even separated permutations. Study 625 equates this to the parity of copies p through uv plus exceptions using that pair. Take the degree of i in H modulo two.

A Petersen copy through oi has two further neighbours at o and contributes twice. A copy containing endpoints centred at o contains o by diameter two, so no extra terms occur. The remaining terms are precisely the exceptional incidences.

    deg_H(i) = K(oi) mod 2

Let k(o) be the row weight and D(o) count exceptional triples having o as a centre. An odd bit needs at least one occurrence. Hence k(o) is at most twice D(o), and total weight is at most 6D.

## 3   Uniqueness of the even-degree representative

By the revised Study 621, C records the parity of odd concurrent transports per pair and differs from H by a cut. C has even degrees since each odd triple contributes two pairs at a point. For labels l giving the cut its row parity at i equals l(i) plus the label sum, using that 57 is odd.

Consequently K gives the cut labels up to flipping an entire row. If two even-degree representatives differ by a cut, its labels must be constant and the representatives coincide. Thus

    C(uv) = H(uv) + K(ou) + K(ov) mod 2

## 4   Comparing directions

Work over the binary field. Use the matching bits b, directed sum matrix D0 and edge bits B of Study 623, adding a subscript to distinguish the matrix from the exceptional count. Let d be the row sums of b. These equal the row sums of B since D0 has zero row sums and its column sums group the nonedges by centre.

With adjacency A put L(oi) equal to B(oi) plus d(o) plus d(i) on edges. This is vertex switching. By Study 621, L gives the cut labels of Section 3. Its row sums are Ad, denoted by rho. We get

    K(oi) = L(oi)+rho(o)     K(oi)+K(io) = rho(o)+rho(i)

## 5   An even subgraph in the all-odd case

For all odd concurrent transports C is the nonedge matrix W. Study 623 gives the following with J all ones and I the identity.

    W = (I+A) B (I+A) + JB + BJ

Multiply on the left by A. Using the square of A equal to A plus J, AJ equal to J and AW zero leaves JBA plus ABJ equal to zero. Thus rho sums to zero on every pair and is constant. Consequently K is symmetric and represents B switched and possibly negated globally.

Switching preserves pentagon signs and global negation replaces m by 56 less m at every angle, still odd. Thus K cannot vanish. Each selected edge needs exceptional incidences in both directions, so there are at most 3D selected edges.

## 6   Limits of inference

Under the all-odd condition H consists of cliques of sizes k and 57 less k, with k even. The appendix lists three hypothetical exception budgets and their vertex bounds. These test necessity only. Small enumeration removes the odd-degree cut from arbitrary H and checks every triple for parity preservation.

Lean checks degree cancellation, label recovery, comparison of directions and nonvanishing given the parity conditions. The graph matrix reduction and hexagon incidences are written proofs. This does not establish positive P.

## A   Local recovery    n = 3

All masks at orders three and five. At seven sample every 131st mask.

       k    r    masks   cost
       0    0        1      0
       0    3        1      0
       2    1        3      1
       2    2        3      1

## A   Local recovery    n = 5

All masks at orders three and five. At seven sample every 131st mask.

       k    r    masks   cost
       0    0        1      0
       0    3       10      0
       0    4       15      0
       0    5       12      0
       0    6       15      0
       0    7       10      0
       0   10        1      0
       2    1       10      1
       2    2       30      1
       2    3       60      1
       2    4      130      1
       2    5      180      1
       2    6      130      1
       2    7       60      1
       2    8       30      1
       2    9       10      1
       4    2       15      2
       4    3       50      2
       4    4       65      2
       4    5       60      2
       4    6       65      2
       4    7       50      2
       4    8       15      2

## A   Local recovery    n = 7

All masks at orders three and five. At seven sample every 131st mask.

       k    r    masks   cost
       0    0        1      0
       0    3        1      0
       0    5        2      0
       0    6        7      0
       0    7       21      0
       0    8       25      0
       0    9       28      0
       0   10       48      0
       0   11       53      0
       0   12       24      0
       0   13       24      0
       0   14       19      0
       0   15        7      0
       0   16        2      0
       2    3        7      1
       2    4       10      1
       2    5       47      1
       2    6      131      1
       2    7      291      1
       2    8      505      1
       2    9      769      1
       2   10      882      1
       2   11      846      1
       2   12      735      1
       2   13      524      1
       2   14      279      1
       2   15      127      1
       2   16       63      1
       2   17       10      1
       2   18        4      1
       4    3        6      2
       4    4       27      2
       4    5       81      2
       4    6      242      2
       4    7      483      2
       4    8      842      2
       4    9     1176      2
       4   10     1474      2
       4   11     1518      2
       4   12     1224      2
       4   13      842      2
       4   14      489      2
       4   15      255      2
       4   16       76      2
       4   17       18      2
       4   18        7      2
       6    4        5      3
       6    5       16      3
       6    6       57      3
       6    7       89      3
       6    8      170      3
       6    9      265      3
       6   10      296      3
       6   11      276      3
       6   12      270      3
       6   13      152      3
       6   14       90      3
       6   15       42      3
       6   16       18      3
       6   17        9      3
       6   18        2      3

## B   Costs at order 57

Hypothetical centred budget z. Last column gives spare endpoints after parity requirements. Feasibility is not asserted.

      k      r     z  P_min  spare
      0   1596     0    532      0
      0   1596   798    266   1596
      0   1596  1596      0   3192
      2   1486     1    495      0
      2   1486   743    248   1484
      2   1486  1486      0   2970
      4   1384     2    461      0
      4   1384   692    231   1380
      4   1384  1384      0   2764
      6   1290     3    429      0
      6   1290   645    215   1284
      6   1290  1290      0   2574
      8   1204     4    400      0
      8   1204   602    201   1196
      8   1204  1204      0   2400
     10   1126     5    374      0
     10   1126   563    188   1116
     10   1126  1126      0   2242
     12   1056     6    350      0
     12   1056   528    176   1044
     12   1056  1056      0   2100
     14    994     7    329      0
     14    994   497    166    980
     14    994   994      0   1974
     16    940     8    311      0
     16    940   470    157    924
     16    940   940      0   1864
     18    894     9    295      0
     18    894   447    149    876
     18    894   894      0   1770
     20    856    10    282      0
     20    856   428    143    836
     20    856   856      0   1692
     22    826    11    272      0
     22    826   413    138    804
     22    826   826      0   1630
     24    804    12    264      0
     24    804   402    134    780
     24    804   804      0   1584
     26    790    13    259      0
     26    790   395    132    764
     26    790   790      0   1554
     28    784    14    257      0
     28    784   392    131    756
     28    784   784      0   1540
     30    786    15    257      0
     30    786   393    131    756
     30    786   786      0   1542
     32    796    16    260      0
     32    796   398    133    764
     32    796   796      0   1560
     34    814    17    266      0
     34    814   407    136    780
     34    814   814      0   1594
     36    840    18    274      0
     36    840   420    140    804
     36    840   840      0   1644
     38    874    19    285      0
     38    874   437    146    836
     38    874   874      0   1710
     40    916    20    299      0
     40    916   458    153    876
     40    916   916      0   1792
     42    966    21    315      0
     42    966   483    161    924
     42    966   966      0   1890
     44   1024    22    334      0
     44   1024   512    171    980
     44   1024  1024      0   2004
     46   1090    23    356      0
     46   1090   545    182   1044
     46   1090  1090      0   2134
     48   1164    24    380      0
     48   1164   582    194   1116
     48   1164  1164      0   2280
     50   1246    25    407      0
     50   1246   623    208   1196
     50   1246  1246      0   2442
     52   1336    26    437      0
     52   1336   668    223   1284
     52   1336  1336      0   2620
     54   1434    27    469      0
     54   1434   717    239   1380
     54   1434  1434      0   2814
     56   1540    28    504      0
     56   1540   770    257   1484
     56   1540  1540      0   3024

