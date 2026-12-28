# Two-cycle grids at the 57-pair boundary

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Study 636 shows that an even-degree nonedge set R with zero matching difference and exactly 57 pairs must be a union of cycles on 57 points. We turn the interaction of any two components into an exact cycle decomposition in the host, exclude repeated components of length three or four and obtain a lower bound of 33 triple toggles for such an R.

## 1   Labels under equality

The host X has parameters (3250,57,0,1). Active points of R are independent in X and no three have a common neighbour. Let c(u,v) denote the centre of any two active points. All these centres are distinct for distinct unordered pairs.

Take an edge xy of R. Each of its 56 matching edges needs another column. Study 636 supplies precisely 55 external labels on the x side and one further opportunity from the other incident pair at x. Any redundancy leaves a private edge, so all opportunities are used once.

For each z of another component the matching edge on the x side starts at c(x,z). If the competing column is zw, it ends at c(y,w). As w belongs to the other component it too gives a label different from x,y. Applying uniqueness from the other side shows the w values are distinct.

## 2   Row permutations

Index cycles of lengths m,n by x(i),y(j). Put c(x(i),y(j)) in row i and column j. Consecutive rows i and i plus one define a column permutation f(i) by Section 1. It sends each column to a neighbour on the second cycle and the corresponding two centres are adjacent in X.

Each step is plus or minus one. Column j has exactly one preimage, either its left neighbour going right or its right neighbour going left. Steps two columns apart therefore agree. Odd n allows only translations. Even n additionally allows pair exchanges on alternating edges.

## 3   Compatibility and orbit length

At cell (i,j) the incoming column in the preceding row and the outgoing column in the next cannot coincide. Otherwise two centres share the current centre and the same column vertex, giving a quadrangle. The preceding and next rows are distinct since m is at least three.

The outgoing column is thus the other neighbour of the current column. Along an orbit the direction of column motion never changes, while row motion always advances by one. The first return occurs exactly at the least common multiple of m and n, with the greatest common divisor giving the number of orbits.

This describes the two-regular subgraph of specified matching edges. Other host edges in the grid are not excluded. When both lengths are three or both four, the specified graph already violates girth.

## 4   Components and filling cost

At most one triangle and one quadrangle can occur as components. With h components the number of vertices is at least five times h less three. Therefore h is at most 12. Equality requires one triangle, one quadrangle and ten pentagons.

Suppose R is the symmetric difference of the pair sets of k triples. Connect triples sharing an unordered pair into clusters. In a connected cluster of s triples, add them in spanning-tree order. The first has three points and each later triple shares a pair, so at most s plus two points are used.

Surviving edges of different clusters are disjoint and each cluster leaves even degrees. Since R has degree two at each active vertex, two contributing clusters cannot share a surviving endpoint. There are at most h contributing clusters. Discarding clusters with zero contribution yields

    57 <= k+2h <= k+24         k >= 33

## 5   Implication for genuine exceptions

Choose either the exceptions of Study 632 or their complement. If the chosen size is odd and at most 19 then the nonedge difference has odd size r at most 57. Empty G forces r equal to 57 by Study 636, which here requires at least 33 triples. Hence G is nonempty and Study 631 gives a Petersen copy.

One cannot directly replace 19 by 31. More triples may give more than 57 pairs. Label budgets would no longer be tight and the grid argument would not apply.

## 6   Certificates and computation

The program enumerates 8531 partitions avoiding repeated short components and traces orbits for the possible adjacent-row permutations. The appendix reports short columns and equal lengths. Lean checks direction consistency, short returns and the component and filling budgets. The text proves distinctness of centres, grid existence and cluster decomposition.

## A   Component counts

Classify partitions by component count and the presence of lengths three and four after excluding repetitions.

      c   3   4   count cost
      1   0   0       1   55
      2   0   0      24   53
      2   0   1       1   53
      2   1   0       1   53
      3   0   0     169   51
      3   0   1      22   51
      3   1   0      23   51
      3   1   1       1   51
      4   0   0     511   49
      4   0   1     140   49
      4   1   0     147   49
      4   1   1      21   49
      5   0   0     831   47
      5   0   1     378   47
      5   1   0     411   47
      5   1   1     120   47
      6   0   0     811   45
      6   0   1     540   45
      6   1   0     603   45
      6   1   1     297   45
      7   0   0     522   43
      7   0   1     454   43
      7   1   0     532   43
      7   1   1     377   43
      8   0   0     230   41
      8   0   1     248   41
      8   1   0     300   41
      8   1   1     282   41
      9   0   0      73   39
      9   0   1      89   39
      9   1   0     116   39
      9   1   1     131   39
     10   0   0      15   37
     10   0   1      22   37
     10   1   0      30   37
     10   1   1      40   37
     11   0   0       2   35
     11   0   1       3   35
     11   1   0       5   35
     11   1   1       7   35
     12   1   1       1   33

## B   Grids between cycles

Small column sizes and equal pairs. Schedules, shortest orbit and total orbits across schedules.

       m    n   maps   length  count
       3    3      2       3      6
       4    3      2      12      2
       5    3      2      15      2
       6    3      2       6      6
       7    3      2      21      2
       8    3      2      24      2
       9    3      2       9      6
      10    3      2      30      2
      11    3      2      33      2
      12    3      2      12      6
      13    3      2      39      2
      14    3      2      42      2
      15    3      2      15      6
      16    3      2      48      2
      17    3      2      51      2
      18    3      2      18      6
      19    3      2      57      2
      20    3      2      60      2
      21    3      2      21      6
      22    3      2      66      2
      23    3      2      69      2
      24    3      2      24      6
      25    3      2      75      2
      26    3      2      78      2
      27    3      2      27      6
      28    3      2      84      2
      29    3      2      87      2
      30    3      2      30      6
      31    3      2      93      2
      32    3      2      96      2
      33    3      2      33      6
      34    3      2     102      2
      35    3      2     105      2
      36    3      2      36      6
      37    3      2     111      2
      38    3      2     114      2
      39    3      2      39      6
      40    3      2     120      2
      41    3      2     123      2
      42    3      2      42      6
      43    3      2     129      2
      44    3      2     132      2
      45    3      2      45      6
      46    3      2     138      2
      47    3      2     141      2
      48    3      2      48      6
      49    3      2     147      2
      50    3      2     150      2
      51    3      2      51      6
      52    3      2     156      2
      53    3      2     159      2
      54    3      2      54      6
       3    4      2      12      2
       4    4      4       4     16
       5    4      2      20      2
       6    4      4      12      8
       7    4      2      28      2
       8    4      4       8     16
       9    4      2      36      2
      10    4      4      20      8
      11    4      2      44      2
      12    4      4      12     16
      13    4      2      52      2
      14    4      4      28      8
      15    4      2      60      2
      16    4      4      16     16
      17    4      2      68      2
      18    4      4      36      8
      19    4      2      76      2
      20    4      4      20     16
      21    4      2      84      2
      22    4      4      44      8
      23    4      2      92      2
      24    4      4      24     16
      25    4      2     100      2
      26    4      4      52      8
      27    4      2     108      2
      28    4      4      28     16
      29    4      2     116      2
      30    4      4      60      8
      31    4      2     124      2
      32    4      4      32     16
      33    4      2     132      2
      34    4      4      68      8
      35    4      2     140      2
      36    4      4      36     16
      37    4      2     148      2
      38    4      4      76      8
      39    4      2     156      2
      40    4      4      40     16
      41    4      2     164      2
      42    4      4      84      8
      43    4      2     172      2
      44    4      4      44     16
      45    4      2     180      2
      46    4      4      92      8
      47    4      2     188      2
      48    4      4      48     16
      49    4      2     196      2
      50    4      4     100      8
      51    4      2     204      2
      52    4      4      52     16
      53    4      2     212      2
       3    5      2      15      2
       4    5      2      20      2
       5    5      2       5     10
       6    5      2      30      2
       7    5      2      35      2
       8    5      2      40      2
       9    5      2      45      2
      10    5      2      10     10
      11    5      2      55      2
      12    5      2      60      2
      13    5      2      65      2
      14    5      2      70      2
      15    5      2      15     10
      16    5      2      80      2
      17    5      2      85      2
      18    5      2      90      2
      19    5      2      95      2
      20    5      2      20     10
      21    5      2     105      2
      22    5      2     110      2
      23    5      2     115      2
      24    5      2     120      2
      25    5      2      25     10
      26    5      2     130      2
      27    5      2     135      2
      28    5      2     140      2
      29    5      2     145      2
      30    5      2      30     10
      31    5      2     155      2
      32    5      2     160      2
      33    5      2     165      2
      34    5      2     170      2
      35    5      2      35     10
      36    5      2     180      2
      37    5      2     185      2
      38    5      2     190      2
      39    5      2     195      2
      40    5      2      40     10
      41    5      2     205      2
      42    5      2     210      2
      43    5      2     215      2
      44    5      2     220      2
      45    5      2      45     10
      46    5      2     230      2
      47    5      2     235      2
      48    5      2     240      2
      49    5      2     245      2
      50    5      2      50     10
      51    5      2     255      2
      52    5      2     260      2
       6    6      4       6     24
       7    7      2       7     14
       8    8      4       8     32
       9    9      2       9     18
      10   10      4      10     40
      11   11      2      11     22
      12   12      4      12     48
      13   13      2      13     26
      14   14      4      14     56
      15   15      2      15     30
      16   16      4      16     64
      17   17      2      17     34
      18   18      4      18     72
      19   19      2      19     38
      20   20      4      20     80
      21   21      2      21     42
      22   22      4      22     88
      23   23      2      23     46
      24   24      4      24     96
      25   25      2      25     50
      26   26      4      26    104
      27   27      2      27     54
      28   28      4      28    112

