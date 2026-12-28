# Recovering host edges from binary projections

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

The matrix identity of Study 630 admits an edge interpretation. In a hypothetical degree-57 Moore graph of diameter two, each exceptional separated triple supplies 162 edges and each Petersen copy supplies 1620. Taking symmetric differences within the two families gives identical sets. Even when a separated matrix term is asymmetric, its restriction to host edges is symmetric.

## 1   Calculation with closed neighbourhoods

Write A for adjacency, W for the nonedge matrix and I for the identity. For a binary matrix M with even row and column sums, sandwiching by W is equivalent to sandwiching by I plus A. Thus the compressed entry ij sums entries on the product of the closed neighbourhoods of i and j.

Take a separated triple x,y,z from the right side of Study 630 with centres a,b,c for xy,yz,xz. Its matrix is triangle adjacency T plus the six incidences U. Opposite vertices of the hexagon have identical rows, as follows.

    x,b : y+z       y,c : x+z       z,a : x+y

## 2   Surviving rows

A closed neighbourhood centred on the hexagon takes three consecutive vertices there, one of each type, and sums to zero. An outside vertex touching two cycle vertices must touch opposite vertices since other distances create a triangle or quadrangle. Those identical rows cancel.

Each cycle vertex has 55 outside neighbours. Exactly one also touches its opposite, namely the unique common neighbour. The other 54 touch only this cycle vertex and will be called its private neighbours. Thus 324 nonzero rows survive.

Each row is the symmetric difference of two endpoint closed neighbourhoods. Distinct endpoints are nonadjacent, their two sets of size 58 meeting only at their centre. Thus each row has weight 114 and the total weight is 36936.

## 3   Symmetry on edges

Take a private neighbour s of b. Its remaining row is the closed-neighbourhood difference of y,z. Since b touches both y and z, both two-step paths from s go through b and cancel on the neighbours of s. Private neighbours of the three centres thus give no edge contribution.

Take instead a private neighbour s of x. The two-step paths to y and z have distinct centres or their common centre would be b, violating privacy. The centre t towards y lies off the hexagon or s touches a second cycle point. It must be private to y. If it touched the opposite c of y, then x,s,t,c would be a quadrangle.

The reverse calculation from t gives the same contribution. Thus the three groups of 54 private neighbours are pairwise perfectly matched. The restriction is symmetric, with 162 unoriented edges and all positive degrees two.

## 4   Contribution of a Petersen copy

Let Q be a copy. An outside vertex touches at most one point of Q since any two nonadjacent vertices already have a common neighbour in the copy. Each copy vertex together with its 54 outside neighbours forms one of ten groups of size 55.

Take the nonedge matrix of the copy. After left multiplication by closed adjacency, every row in a group becomes the original row of the representative. For an outsider this follows from unique contact. For a representative the Petersen adjacency times Petersen nonadjacency is zero in the binary field. Right multiplication is analogous. Each nonedge therefore expands to a complete bipartite graph between groups.

Each representative has six nonneighbours in Q, giving row weight 330. Restricting to host edges leaves only the 54 matching edges between outside neighbours of each such group pair. From an outsider on one side the centre towards the other representative must be in the opposite group. Reverse uniqueness gives a matching.

    full weight = 550*330 = 181500      host edges = 30*54 = 1620

## 5   Reading a positive bound

Let G be the symmetric difference of the edge sets for all exceptional separated triples. Study 630 identifies G with the symmetric difference of the copy contributions. Counting edges, active vertices and local degrees gives

    P >= max { ceil(edges(G)/1620), ceil(vertices_active(G)/540), ceil(maxdeg(G)/6) }

Any surviving edge certifies positivity. If G is empty one may still test the nonedge part of the full matrix, with at most 178260 ordered entries per copy there. Vanishing of both tests does not imply absence of copies.

## 6   Independent calculation

The program takes 297 separated triples in the degree-seven Moore graph, multiplies by closed neighbourhoods and restricts to edges. Each yields 12 active vertices and 12 edges. A specified Petersen copy gives forty outsiders of degree six. This smaller graph tests the local matrix operations only.

Lean checks row cancellation, cardinalities, support budgets and positivity thresholds. The text proves the closed-neighbourhood interpretation, private-neighbour claims and matching bijections.

## A   Hexagon tests at degree seven

First hundred triples, then every 53rd. Last column lists component lengths in the edge support.

       id   x  y  z     a  b  c    cycles
        1   0  2  5     1 37 25     12
        2   0  2  6     1 32 45     12
        3   0  2  7     1 27 40     12
        4   0  2  8     1 47 35     12
        5   0  2  9     1 42 30     12
        6   0  2 10     1 32 25     12
        7   0  2 11     1 42 35     12
        8   0  2 12     1 27 45     12
        9   0  2 13     1 37 30     12
       10   0  2 14     1 47 40     12
       11   0  2 15     1 47 25     12
       12   0  2 16     1 37 40     12
       13   0  2 17     1 27 30     12
       14   0  2 18     1 42 45     12
       15   0  2 19     1 32 35     12
       16   0  2 20     1 42 25     12
       17   0  2 21     1 47 30     12
       18   0  2 22     1 27 35     12
       19   0  2 23     1 32 40     12
       20   0  2 24     1 37 45     12
       21   0  2 28     1  3 25     12
       22   0  2 29     1 27  4     12
       23   0  2 33     1  3 30     12
       24   0  2 34     1 32  4     12
       25   0  2 38     1  3 35     12
       26   0  2 39     1 37  4     12
       27   0  2 43     1  3 40     12
       28   0  2 44     1 42  4     12
       29   0  2 48     1  3 45     12
       30   0  2 49     1 47  4     12
       31   0  3  5     4 43 25     12
       32   0  3  6     4 38 45     12
       33   0  3  7     4 33 40     12
       34   0  3  8     4 28 35     12
       35   0  3  9     4 48 30     12
       36   0  3 10     4 48 25     12
       37   0  3 11     4 33 35     12
       38   0  3 12     4 43 45     12
       39   0  3 13     4 28 30     12
       40   0  3 14     4 38 40     12
       41   0  3 15     4 33 25     12
       42   0  3 16     4 48 40     12
       43   0  3 17     4 38 30     12
       44   0  3 18     4 28 45     12
       45   0  3 19     4 43 35     12
       46   0  3 20     4 38 25     12
       47   0  3 21     4 43 30     12
       48   0  3 22     4 48 35     12
       49   0  3 23     4 28 40     12
       50   0  3 24     4 33 45     12
       51   0  3 26     4 28  1     12
       52   0  3 27     4  2 25     12
       53   0  3 31     4 33  1     12
       54   0  3 32     4  2 30     12
       55   0  3 36     4 38  1     12
       56   0  3 37     4  2 35     12
       57   0  3 41     4 43  1     12
       58   0  3 42     4  2 40     12
       59   0  3 46     4 48  1     12
       60   0  3 47     4  2 45     12
       61   0  5  7    25  6 40     12
       62   0  5  8    25  9 35     12
       63   0  5 11    25 49 35     12
       64   0  5 12    25 43 45     12
       65   0  5 13    25 37 30     12
       66   0  5 14    25 31 40     12
       67   0  5 16    25 37 40     12
       68   0  5 17    25 49 30     12
       69   0  5 18    25 31 45     12
       70   0  5 19    25 43 35     12
       71   0  5 21    25 43 30     12
       72   0  5 22    25 31 35     12
       73   0  5 23    25 49 40     12
       74   0  5 24    25 37 45     12
       75   0  5 26    25  6  1     12
       76   0  5 29    25  9  4     12
       77   0  5 32    25  6 30     12
       78   0  5 33    25 31 30     12
       79   0  5 34    25 31  4     12
       80   0  5 36    25  9  1     12
       81   0  5 38    25  6 35     12
       82   0  5 39    25 37  4     12
       83   0  5 41    25 43  1     12
       84   0  5 42    25  9 40     12
       85   0  5 44    25  6  4     12
       86   0  5 46    25 49  1     12
       87   0  5 47    25 49 45     12
       88   0  5 48    25  9 45     12
       89   0  6  8    45  7 35     12
       90   0  6  9    45  5 30     12
       91   0  6 10    45 32 25     12
       92   0  6 11    45 26 35     12
       93   0  6 13    45 44 30     12
       94   0  6 14    45 38 40     12
       95   0  6 15    45 44 25     12
       96   0  6 16    45 26 40     12
       97   0  6 17    45 38 30     12
       98   0  6 19    45 32 35     12
       99   0  6 20    45 38 25     12
      100   0  6 21    45 26 30     12
      106   0  6 31    45  5  1     12
      159   0  8 31    35 34  1     12
      212   0 10 37    25 39 35     12
      265   0 12 46    45 13  1     12
      318   0 15 29    25 19  4     12
      371   0 18 21    45 39 30     12
      424   0 21 27    30 22 25     12
      477   0 24 43    45 41 40     12
      530   0 29 36     4  9  1     12
      583   0 36 37     1 39 35     12
      636   1  3 10     2 48 41     12
      689   1  4 47     0 49  2     12
      742   1  6 42    26 44  2     12
      795   1  8 40    41  7  0     12
      848   1 10 47    41 14  2     12
      901   1 13 21    46 30 26     12
      954   1 15 37    36 16  2     12
     1007   1 18 30    31 17  0     12
     1060   1 21 37    26 39  2     12
     1113   1 25 33     0 15 31     12
     1166   1 29 47    26 14  2     12
     1219   1 35 49     0 11 46     12
     1272   2  4 16     3 34 37     12
     1325   2  6 15    32 44 47     12
     1378   2  8 16    47 34 37     12
     1431   2 10 18    32 39 42     12
     1484   2 12 28    27 13  3     12
     1537   2 14 43    47 40  3     12
     1590   2 17 34    27 16 32     12
     1643   2 20 33    42 24  3     12
     1696   2 23 48    32 22  3     12
     1749   2 28 44     3 13 42     12
     1802   2 34 36    32 12  1     12
     1855   2 44 45    42  6 47     12
     1908   3  6 34    38 32  4     12
     1961   3  8 36    28  9 38     12
     2014   3 10 37    48 39  2     12
     2067   3 13 15    28 44 33     12
     2120   3 15 32    33 19  2     12
     2173   3 18 24    28 45 33     12
     2226   3 21 29    43 26  4     12
     2279   3 24 47    33 45  2     12
     2332   3 29 37     4 24  2     12
     2385   3 35 41    38  8 43     12
     2438   4  5 16    49 37 34     12
     2491   4  7 14    39 40 29     12
     2544   4  9 15    29 36 44     12
     2597   4 11 21    49 26 39     12
     2650   4 13 33    44 30  3     12
     2703   4 16 21    34 26 39     12
     2756   4 18 47    39 45 49     12
     2809   4 22 25    44 27  0     12
     2862   4 25 47     0 15 49     12
     2915   4 30 43     0 21  3     12
     2968   4 37 38    39 35  3     12
     3021   5  7 36     6 39  9     12
     3074   5 10 47    25 14 49     12
     3127   5 13 21    37 30 43     12
     3180   5 15 40    25 16 43     12
     3233   5 18 32    31 19  6     12
     3286   5 21 36    43 39  9     12
     3339   5 26 34     6 16 31     12
     3392   5 29 46     9 19 49     12
     3445   5 35 47    37  8 49     12
     3498   6  8 22     7 35 44     12
     3551   6 10 35    32 11 38     12
     3604   6 12 42    45 11 44     12
     3657   6 15 27    44 25  7     12
     3710   6 18 20    45 42 38     12
     3763   6 21 24    26 20 45     12
     3816   6 24 40    45 23  7     12
     3869   6 29 37    26 24  5     12
     3922   6 34 49    32  4  5     12
     3975   7  9 14     8 29 40     12
     4028   7 11 22    33 35 27     12
     4081   7 13 35    46 37  8     12
     4134   7 16 21    40 26 39     12
     4187   7 18 49    39 17 46     12
     4240   7 22 28    27 23  8     12
     4293   7 25 44    27 15  6     12
     4346   7 30 43    33 21 40     12
     4399   7 37 41    39 24  8     12
     4452   8 10 45    41 48 47     12
     4505   8 13 19    28 46 35     12
     4558   8 15 37    47 16 35     12
     4611   8 18 30    28 17  9     12
     4664   8 21 33    47 30  7     12
     4717   8 25 30    28  0  9     12
     4770   8 29 44     9  4 41     12
     4823   8 36 46     9  1  7     12
     4876   9 10 26    48 11 29     12
     4929   9 12 35    36 11  8     12
     4982   9 15 18    36 19 42     12
     5035   9 17 43    30 41  5     12
     5088   9 20 43    42 21  5     12
     5141   9 24 34    29 20  8     12
     5194   9 27 46    29  7 48     12
     5247   9 34 40     8 16 42     12
     5300   9 46 47    48 49  8     12
     5353  10 15 37    25 16 39     12
     5406  10 18 29    39 19 14     12
     5459  10 21 34    39 20 32     12
     5512  10 26 30    11 21 32     12
     5565  10 29 44    14  4 41     12
     5618  10 35 46    11 19 48     12
     5671  11 13 25    12 28 10     12
     5724  11 16 22    26 48 35     12
     5777  11 18 48    42 45 10     12
     5830  11 22 28    35 23 26     12
     5883  11 25 47    10 15 49     12
     5936  11 30 43    33 21 12     12
     5989  11 38 40    35 14 42     12
     6042  12 15 18    36 19 45     12
     6095  12 17 42    27 18 11     12
     6148  12 20 44    34 42 13     12
     6201  12 24 31    45 33 34     12
     6254  12 29 31    27 14 34     12
     6307  12 33 40    11  7 43     12
     6360  12 48 49    45 46 11     12
     6413  13 17 39    30 18 37     12
     6466  13 20 39    46 21 37     12
     6519  13 24 27    37 29 12     12
     6572  13 27 41    12 17 44     12
     6625  13 34 38    12 20 14     12
     6678  13 43 49    12  5 46     12
     6731  14 17 34    38 16 31     12
     6784  14 20 37    38 24 13     12
     6837  14 24 25    29 20 10     12
     6890  14 27 42    29  2 40     12
     6943  14 34 37    31 16 13     12
     6996  14 44 45    13  6 47     12
     7049  15 21 27    47 22 25     12
     7102  15 24 43    33 41 19     12
     7155  15 29 37    19 24 16     12
     7208  15 35 39    19 37 36     12
     7261  16 18 25    17 28 15     12
     7314  16 21 44    26 22 15     12
     7367  16 25 39    15 10 37     12
     7420  16 30 35    17  0 37     12
     7473  16 36 42    15  9 40     12
     7526  17 20 22    38 21 27     12
     7579  17 23 35    49 22 38     12
     7632  17 28 33    18  3 30     12
     7685  17 33 39    30  7 18     12
     7738  17 42 46    18 20 49     12
     7791  18 22 38    31 35 17     12
     7844  18 26 30    28 21 17     12
     7897  18 32 38    19  6 17     12
     7950  18 37 48    39 16 45     12
     8003  19 21 42    43 20 18     12
     8056  19 25 38    15 20 35     12
     8109  19 30 31    32 33 18     12
     8162  19 37 42    35  2 18     12
     8215  20 23 35    24 22 38     12
     8268  20 29 31    24 14 34     12
     8321  20 33 48    24  3 46     12
     8374  21 23 34    22 32 20     12
     8427  21 28 42    26 18 20     12
     8480  21 33 45    30 24 47     12
     8533  21 42 45    20 18 47     12
     8586  22 28 39    23 18 21     12
     8639  22 33 47    31 15 21     12
     8692  22 42 45    44 18 48     12
     8745  23 27 46    22  7 49     12
     8798  23 34 44    32  4 22     12
     8851  24 25 26    20 28 29     12
     8904  24 28 43    23  3 41     12
     8957  24 35 44    37 22 41     12
     9010  25 26 39    28 21 10     12
     9063  25 31 44     5 22 15     12
     9116  25 36 37    15 39  5     12
     9169  25 43 46     5 19 20     12
     9222  26 31 43     1  5 21     12
     9275  26 35 48    11 22 16     12
     9328  26 43 45    21 12  6     12
     9381  27 31 41    22  1 17     12
     9434  27 35 47    22  8  2     12
     9487  27 43 44    12 41 22     12
     9540  28 31 40    18 14 23     12
     9593  28 35 46     8 19 13     12
     9646  28 42 49    18 11 23     12
     9699  29 32 48    19 10  9     12
     9752  29 37 48    24 16  9     12
     9805  30 31 39    33 18 21     12
     9858  30 37 49    13  5 17     12
     9911  31 32 40    34 23 14     12
     9964  31 39 48    18 10 22     12
    10017  32 35 45    19  0  6     12
    10070  32 42 48     2  9 10     12
    10123  33 37 43    24  5  3     12
    10176  34 35 36     8 38 12     12
    10229  34 41 46     8  1 20     12
    10282  35 42 43    11 40 19     12
    10335  36 44 49    15  4 23     12
    10388  38 39 47    36 21 14     12
    10441  39 43 49    21  5  4     12
    10494  43 47 48    21 45  3     12

## B   One compressed copy

All fifty row supports, encoded in hexadecimal.

     row     full mask        edge mask     w  edge
       0  18c633def7bcc                0   30    0
       1  318c63bdef7b8                0   30    0
       2  2318c77bdef71                0   30    0
       3   6318ef7bdee3                0   30    0
       4   c6319ef7bde6                0   30    0
       5  3def7a5294a5e    2082080000240   30    6
       6  3bdef4a5294bd     3041000000a0   30    6
       7  37bded4a5295b     418200000140   30    6
       8  2f7bde94a5297     820c00000280   30    6
       9  1ef7bd294a52f    1041040000120   30    6
      10  3def7a5294a5e    1028100004800   30    6
      11  3bdef4a5294bd    2040a00001400   30    6
      12  37bded4a5295b     281400002800   30    6
      13  2f7bde94a5297     502040005000   30    6
      14  1ef7bd294a52f     814080002400   30    6
      15  3def7a5294a5e     901200090000   30    6
      16  3bdef4a5294bd    1012400028000   30    6
      17  37bded4a5295b    2024040050000   30    6
      18  2f7bde94a5297     2480800a0000   30    6
      19  1ef7bd294a52f     480900048000   30    6
      20  3def7a5294a5e     444401200000   30    6
      21  3bdef4a5294bd     888040500000   30    6
      22  37bded4a5295b    1100880a00000   30    6
      23  2f7bde94a5297    2011101400000   30    6
      24  1ef7bd294a52f     222200900000   30    6
      25  3def7a5294a5e                0   30    0
      26  3bdef4a5294bd                0   30    0
      27  37bded4a5295b                0   30    0
      28  2f7bde94a5297                0   30    0
      29  1ef7bd294a52f                0   30    0
      30  18c633def7bcc        300222200   30    6
      31  318c63bdef7b8        600444020   30    6
      32  2318c77bdef71        440880440   30    6
      33   6318ef7bdee3         c1008880   30    6
      34   c6319ef7bde6        180111100   30    6
      35  18c633def7bcc       6000480900   30    6
      36  318c63bdef7b8       c000809200   30    6
      37  2318c77bdef71       8801012020   30    6
      38   6318ef7bdee3       1800124040   30    6
      39   c6319ef7bde6       3000240480   30    6
      40  18c633def7bcc      c0000814080   30    6
      41  318c63bdef7b8     180001020500   30    6
      42  2318c77bdef71     110000140a00   30    6
      43   6318ef7bdee3      30000281020   30    6
      44   c6319ef7bde6      6000040a040   30    6
      45  18c633def7bcc    1800001041040   30    6
      46  318c63bdef7b8    3000000182080   30    6
      47  2318c77bdef71    220000020c100   30    6
      48   6318ef7bdee3     600000410600   30    6
      49   c6319ef7bde6     c00000820820   30    6

