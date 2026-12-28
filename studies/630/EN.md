# Four-point vectors and a second direction for Petersen bounds

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Study 625 derives Petersen copies from an upper bound on exceptional separated triples D when all concurrent transports are odd. A different inequality follows from projection overlap. In that setting 2P+D is at least 784. A more general statement allows even concurrent transports F and yields a table of thresholds.

Numerically Study 625 is stronger at small D. The new information is a rank calculation for specified exceptional configurations using only binary multiplicities.

## 1   Bringing copies back into the projection

Let X have parameters (3250,57,0,1), with adjacency A and nonedge matrix W. All matrix ranks are binary. Form Z by adding the nonedge matrices of individual Petersen copies extended by zero.

For a triple R let T(R) be triangle adjacency. By Study 625 the parity matrix H of even-cell counts equals Z plus the T terms of all exceptional separated triples. An exception has an even number of longer even cycles, of length at least four, in the residual transport.

Study 627 gives H differing from the concurrent marks C by AK plus the transpose of K times A. Here K sums directed incidences from three centres to the respective endpoints. Study 628 also gives WCW equal to WKW. Since WA vanishes,

    W Z W = sum_D W (T(R)+U) W

Here U contains the six directed centre incidences for this triple. Each copy on the left contributes rank at most four. Label the Petersen graph by two-subsets of five elements. Its nonedge matrix is the transpose of the element-pair incidence matrix times itself. All ten columns have even weight, giving rank at most four.

## 2   A product of two thin matrices

For R equal to x,y,z let a,b,c be the centres of xy,yz,xz. Let Y collect the first two nonzero columns of each T plus U and L collect two endpoint differences. The third column is the sum of the first two, giving

    Y1 = y+z+a+c        Y2 = x+z+a+b
    L1 = x+z            L2 = y+z
    W Z W = (W Y) (W L)^T

Vertex letters denote unit vectors. Write t and r for the ranks of WY and WL. The intermediate space has dimension 2D. The image of the right factor can lose at most 2D less t dimensions to the kernel of the left. Hence

    4P >= t+r-2D

In the identity decomposition of Study 628 all separated row spaces lie in the column space of WL. Concurrent terms add at most 2F dimensions. Thus r is at least 1520 less 2F.

## 3   Short vectors survive

If W kills a nonzero even vector v then Av=v. Choose one support point. Each of its 57 neighbours outside the support must have another support neighbour. Neighbours inside the support serve as their own witnesses.

These witnesses are distinct. Sharing between two outside neighbours gives a quadrangle and sharing between inside and outside gives a triangle. At least 57 support points beyond the original are needed. In particular no nonzero even vector of weight at most 56 vanishes.

## 4   Sums of up to seven columns

For F less than 760 the endpoint union has at least 1521 less 2F points since the columns of L have even weight there. Y covers those endpoints. In an original column basis of Y a row zero throughout the basis is zero throughout Y. Thus at least g four-point columns are independent.

    g = ceil((1521-2F)/4)

Select g independent columns and take sums over subsets of size at most seven. The difference of two distinct sums is nonzero with support at most fourteen times four. Section 3 guarantees distinctness after W. Hence

    2^t >= sum_{j=0}^7 binom(g,j)        4P+2D+2F >= 1520+t

## 5   Values and limits

For zero F we have g equal to 381 and the subset count is 222910374049964, exceeding two to the power 47. Thus t is at least 48, giving the opening bound. Appendix A lists all changes of the rounded logarithm. Between changes the final-column bound falls by one per additional F.

Even with a complete exception list the left matrix could vanish through cancellation among several copies. Only the one-way rank bound is used. Vanishing of the matrix does not certify absence of copies.

Lean checks the subset capacity, support budgets, rank loss and thresholds. Two integer algorithms compute subset counts for every F and the program checks Petersen rank and all six centre orders. The text proves the matrix factorization and distinctness of witnesses.

## A   Complete logarithmic breakpoints

First F at each t. Final column bounds D plus twice P at the displayed F.

       F     r    g             volume    t  cost
       0  1520  381    222910374049964   48   784
      49  1422  356    138258362761304   47   735
     115  1290  323     69698830365576   46   668
     175  1170  293     35072581308464   45   608
     231  1058  265     17275896162934   44   551
     281   958  240      8586767453029   43   501
     325   870  218      4355274652384   42   456
     367   786  197      2128845037440   41   414
     403   714  179      1080904267176   40   377
     437   646  162       533220798772   39   343
     467   586  147       267765396200   38   312
     495   530  133       131588739680   37   284
     519   482  121        67191221230   36   259
     541   438  110        34092033988   35   237
     563   394   99        16083010120   34   214
     581   358   90         8140616224   33   196
     597   326   82         4181044988   32   179
     613   294   74         2002156840   31   163
     627   266   67          979918216   30   148
     639   242   61          498305036   29   136
     651   218   55          235764992   28   123
     661   198   50          118145036   27   113
     669   182   46           64441700   26   104
     677   166   42           33199096   25    96
     685   150   38           15965872   24    87
     693   134   34            7055732   23    79
     699   122   31            3572224   22    72
     705   110   28            1683218   21    66
     709   102   26             971712   20    61
     715    90   23             390656   19    55
     719    82   21             198440   18    50
     723    74   19              94184   17    46
     725    70   18              63004   16    43
     729    62   16              26333   15    39
     731    58   15              16384   14    36
     735    50   13               5812   13    32
     737    46   12               3302   12    29
     739    42   11               1816   11    27
     741    38   10                968   10    24
     743    34    9                502    9    22
     745    30    8                255    8    19
     747    26    7                128    7    17
     749    22    6                 64    6    14
     751    18    5                 32    5    12
     753    14    4                 16    4     9
     755    10    3                  8    3     7
     757     6    2                  4    2     4
     759     2    1                  2    1     2

## B   Subset sums    F = 0

Radius, subset size, support cap for comparisons, summand, running total and bits.

      j   k   cap              choose              total bit
      1   0     8                  1                  1   0
      1   1     8                381                382   9
      2   0    16                  1                  1   0
      2   1    16                381                382   9
      2   2    16              72390              72772  17
      3   0    24                  1                  1   0
      3   1    24                381                382   9
      3   2    24              72390              72772  17
      3   3    24            9145270            9218042  24
      4   0    32                  1                  1   0
      4   1    32                381                382   9
      4   2    32              72390              72772  17
      4   3    32            9145270            9218042  24
      4   4    32          864228015          873446057  30
      5   0    40                  1                  1   0
      5   1    40                381                382   9
      5   2    40              72390              72772  17
      5   3    40            9145270            9218042  24
      5   4    40          864228015          873446057  30
      5   5    40        65162792331        66036238388  36
      6   0    48                  1                  1   0
      6   1    48                381                382   9
      6   2    48              72390              72772  17
      6   3    48            9145270            9218042  24
      6   4    48          864228015          873446057  30
      6   5    48        65162792331        66036238388  36
      6   6    48      4083534986076      4149571224464  42
      7   0    56                  1                  1   0
      7   1    56                381                382   9
      7   2    56              72390              72772  17
      7   3    56            9145270            9218042  24
      7   4    56          864228015          873446057  30
      7   5    56        65162792331        66036238388  36
      7   6    56      4083534986076      4149571224464  42
      7   7    56    218760802825500    222910374049964  48

## B   Subset sums    F = 200

Radius, subset size, support cap for comparisons, summand, running total and bits.

      j   k   cap              choose              total bit
      1   0     8                  1                  1   0
      1   1     8                281                282   9
      2   0    16                  1                  1   0
      2   1    16                281                282   9
      2   2    16              39340              39622  16
      3   0    24                  1                  1   0
      3   1    24                281                282   9
      3   2    24              39340              39622  16
      3   3    24            3658620            3698242  22
      4   0    32                  1                  1   0
      4   1    32                281                282   9
      4   2    32              39340              39622  16
      4   3    32            3658620            3698242  22
      4   4    32          254274090          257972332  28
      5   0    40                  1                  1   0
      5   1    40                281                282   9
      5   2    40              39340              39622  16
      5   3    40            3658620            3698242  22
      5   4    40          254274090          257972332  28
      5   5    40        14086784586        14344756918  34
      6   0    48                  1                  1   0
      6   1    48                281                282   9
      6   2    48              39340              39622  16
      6   3    48            3658620            3698242  22
      6   4    48          254274090          257972332  28
      6   5    48        14086784586        14344756918  34
      6   6    48       647992090956       662336847874  40
      7   0    56                  1                  1   0
      7   1    56                281                282   9
      7   2    56              39340              39622  16
      7   3    56            3658620            3698242  22
      7   4    56          254274090          257972332  28
      7   5    56        14086784586        14344756918  34
      7   6    56       647992090956       662336847874  40
      7   7    56     25456832144700     26119168992574  45

## B   Subset sums    F = 500

Radius, subset size, support cap for comparisons, summand, running total and bits.

      j   k   cap              choose              total bit
      1   0     8                  1                  1   0
      1   1     8                131                132   8
      2   0    16                  1                  1   0
      2   1    16                131                132   8
      2   2    16               8515               8647  14
      3   0    24                  1                  1   0
      3   1    24                131                132   8
      3   2    24               8515               8647  14
      3   3    24             366145             374792  19
      4   0    32                  1                  1   0
      4   1    32                131                132   8
      4   2    32               8515               8647  14
      4   3    32             366145             374792  19
      4   4    32           11716640           12091432  24
      5   0    40                  1                  1   0
      5   1    40                131                132   8
      5   2    40               8515               8647  14
      5   3    40             366145             374792  19
      5   4    40           11716640           12091432  24
      5   5    40          297602656          309694088  29
      6   0    48                  1                  1   0
      6   1    48                131                132   8
      6   2    48               8515               8647  14
      6   3    48             366145             374792  19
      6   4    48           11716640           12091432  24
      6   5    48          297602656          309694088  29
      6   6    48         6249655776         6559349864  33
      7   0    56                  1                  1   0
      7   1    56                131                132   8
      7   2    56               8515               8647  14
      7   3    56             366145             374792  19
      7   4    56           11716640           12091432  24
      7   5    56          297602656          309694088  29
      7   6    56         6249655776         6559349864  33
      7   7    56       111600996000       118160345864  37

