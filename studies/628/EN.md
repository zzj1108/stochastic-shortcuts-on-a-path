# The nonedge projection forces 760 exceptional triples

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Let X be simple with parameters (3250,57,0,1). Use the two exception counts D and F of Study 625. We prove D+F is at least 760 without uniform concurrent signs or a restriction on the Petersen count. The key is to recover a nonedge projection from directed incidences of rank at most two.

## 1   Projection over two fields

Let A be adjacency and W the indicator of distinct nonadjacent pairs. Over the integers the square of A is 56I less A plus J. Diameter two implies connectivity. Off the constants the eigenvalues belong to 7 and negative 8. Dimension and trace zero determine the multiplicities.

    x+y=3249      57+7x-8y=0      x=1729      y=1520

The real orthogonal projector to the negative-eight eigenspace is given below. Its denominator is odd, allowing entrywise reduction modulo two. The numerator reduces to I plus A plus J.

    Q = (A-57I)(A-7I)/975         Q mod 2 = W

Rank preservation needs justification. Characteristic polynomial coefficients use additions and multiplications, hence reduce coefficientwise. The two roots zero and one retain multiplicities 1730 and 1520. Idempotence gives the direct sum of kernel and image with identity on the image. Thus the rank is exactly 1520.

## 2   Removing orientation corrections

Work over the binary field. Study 623 uses C for the parity of odd concurrent transports at each nonedge and B for the edge bits induced by local sums. Its identity without a uniform-sign hypothesis reads

    C+AC+CA = (I+A) B (I+A) + JB + BJ

Since W squares to W and kills A and J, multiplying on both sides by W gives WCW equal to WBW. Let K be the directed exception matrix of Study 627 and d the row sums of B. Its directed formula reads

    K = B + diag(d+Ad) A + A diag(d)
    W K W = W B W = W C W

Symmetry of K is unnecessary. The two factors W remove adjacency on the left and right separately, producing symmetric compression.

## 3   Concurrent contributions

For each even concurrent triple take the undirected triangle adjacency matrix T on its vertices. F counts these triples. Each nonedge has 55 choices, so pairwise counting yields

    C = W + sum_F T

The first two nonzero columns are independent and the third is their sum, so T has rank two. This triangle records nonedges in a matrix and creates no triangle in X.

## 4   Separated contributions

For independent x,y,z with no common neighbour write a,b,c for the centres of xy,yz,xz. Count the triple in D when the residual transport has an even number of even cycles of length at least four. Let U record six ones directed from centres to endpoints.

    U e_x = e_a+e_c     U e_y = e_a+e_b     U e_z = e_b+e_c

Other columns vanish and rank is again two. By definition K sums these U. Section 2 now gives the central decomposition.

    W = sum_D W U W + sum_F W T W

## 5   Dimension and equality constraints

Each image has dimension at most two. The image of a sum lies in the sum of images, so 1520 is at most twice the combined count. At 760 every term retains two dimensions and the images split the image of W as a direct sum. Transposition gives the analogous condition on row spaces.

Joining pairs within each centre triple and each F triple, no pair may be repeated across terms at equality. Otherwise two images share W applied to the sum of the two unit vectors. This vector is nonzero because distinct vertices have different closed neighbourhoods. The same applies to endpoint triples.

More generally if compression and dependencies together lose k dimensions, the combined count must increase by at least half of k rounded up. This tests concrete candidates individually.

## 6   Relation to positivity

With zero F this result forces at least 760 exceptions of type D. Study 625 establishes positivity up to 849333 such exceptions. The two inequalities point in different directions. The upper estimate is still needed.

The appendices perform binary elimination and triple compression on two smaller Moore graphs, with ranks four and twenty-eight. The Latin correction differs there, so the tests address only projections and ranks. Lean checks multiplicities, reduction arithmetic, finite rank budgets and thresholds. The text supplies matrix interpretation, rank subadditivity and graph reduction.

## A   Binary projection    d = 3

Column mask in hexadecimal, weight and prefix rank.

      i           W[i]   wt rank
      0              7e    6    1
      1             19d    6    2
      2             2ab    6    3
      3             347    6    4
      4             1e3    6    4
      5             2d5    6    4
      6             339    6    4
      7             336    6    4
      8             2da    6    4
      9             1ec    6    4

## B   Triple compression    d = 3

Rows with first vertex zero and second at most four. Types denote operator shapes only.

    T    x  y  z     a  b  c    r
    D   0  1  2     9  6  8    2
    D   0  1  3     9  5  7    2
    F   0  1  4     9  9  9    2
    D   0  2  3     8  4  7    2
    F   0  2  5     8  8  8    2
    F   0  3  6     7  7  7    2
    D   0  4  5     9  3  8    2
    D   0  4  6     9  2  7    2

## A   Binary projection    d = 7

Column mask in hexadecimal, weight and prefix rank.

      i           W[i]   wt rank
      0   3def7bdffffec   42    1
      1   3bdef7bfffff8   42    2
      2   37bdef7fffff1   42    3
      3   2f7bdefffffe3   42    4
      4   1ef7bdfffffe6   42    5
      5   1f7df7dfffd9f   42    6
      6   3cfbefbffff1f   42    7
      7   3be7df7fffe3f   42    8
      8   37df3effffc7f   42    9
      9   2fbef9ffffcdf   42   10
     10   2fd7efdffb3ff   42   11
     11   1fbf5fbffe3ff   42   12
     12   3d7ebf7ffc7ff   42   13
     13   3afdfafff8fff   42   14
     14   37ebf5fff9bff   42   15
     15   36fedfdf67fff   42   16
     16   2fedbfbfc7fff   42   17
     17   1fdbfb7f8ffff   42   18
     18   3db7f6ff1ffff   42   19
     19   3b7f6dff37fff   42   20
     20   3bbbbfccfffff   42   21
     21   3777fbb8fffff   42   22
     22   2eff7771fffff   42   23
     23   1feeeee3fffff   42   24
     24   3ddddde6fffff   42   24
     25   3ffffe5ef7bde   42   25
     26   3ffffcbdef7bd   42   25
     27   3ffffd5bdef7b   42   25
     28   3ffffe97bdef7   42   25
     29   3ffffd2f7bdef   42   25
     30   3fffcbfddddfe   42   26
     31   3fff97fbbbfdd   42   26
     32   3fffabf77fbbb   42   26
     33   3fffd3eff7777   42   26
     34   3fffa7feeeeef   42   26
     35   3ff97ffb7f6fe   42   27
     36   3ff2fff7f6dfd   42   27
     37   3ff57fefedfdb   42   27
     38   3ffa7ffedbfb7   42   27
     39   3ff4fffdbfb6f   42   27
     40   3f2ffff7ebf7e   42   28
     41   3e5fffefdfafd   42   28
     42   3eaffffebf5fb   42   28
     43   3f4ffffd7efd7   42   28
     44   3e9ffffbf5faf   42   28
     45   25ffffefbefbe   42   28
     46    bfffffe7df7d   42   28
     47   15fffffdf3efb   42   28
     48   29fffffbef9f7   42   28
     49   13fffff7df7cf   42   28

## B   Triple compression    d = 7

Rows with first vertex zero and second at most four. Types denote operator shapes only.

    T    x  y  z     a  b  c    r
    D   0  2  5     1 37 25    2
    D   0  2  6     1 32 45    2
    D   0  2  7     1 27 40    2
    D   0  2  8     1 47 35    2
    D   0  2  9     1 42 30    2
    D   0  2 10     1 32 25    2
    D   0  2 11     1 42 35    2
    D   0  2 12     1 27 45    2
    D   0  2 13     1 37 30    2
    D   0  2 14     1 47 40    2
    D   0  2 15     1 47 25    2
    D   0  2 16     1 37 40    2
    D   0  2 17     1 27 30    2
    D   0  2 18     1 42 45    2
    D   0  2 19     1 32 35    2
    D   0  2 20     1 42 25    2
    D   0  2 21     1 47 30    2
    D   0  2 22     1 27 35    2
    D   0  2 23     1 32 40    2
    D   0  2 24     1 37 45    2
    F   0  2 26     1  1  1    2
    D   0  2 28     1  3 25    2
    D   0  2 29     1 27  4    2
    F   0  2 31     1  1  1    2
    D   0  2 33     1  3 30    2
    D   0  2 34     1 32  4    2
    F   0  2 36     1  1  1    2
    D   0  2 38     1  3 35    2
    D   0  2 39     1 37  4    2
    F   0  2 41     1  1  1    2
    D   0  2 43     1  3 40    2
    D   0  2 44     1 42  4    2
    F   0  2 46     1  1  1    2
    D   0  2 48     1  3 45    2
    D   0  2 49     1 47  4    2
    D   0  3  5     4 43 25    2
    D   0  3  6     4 38 45    2
    D   0  3  7     4 33 40    2
    D   0  3  8     4 28 35    2
    D   0  3  9     4 48 30    2
    D   0  3 10     4 48 25    2
    D   0  3 11     4 33 35    2
    D   0  3 12     4 43 45    2
    D   0  3 13     4 28 30    2
    D   0  3 14     4 38 40    2
    D   0  3 15     4 33 25    2
    D   0  3 16     4 48 40    2
    D   0  3 17     4 38 30    2
    D   0  3 18     4 28 45    2
    D   0  3 19     4 43 35    2
    D   0  3 20     4 38 25    2
    D   0  3 21     4 43 30    2
    D   0  3 22     4 48 35    2
    D   0  3 23     4 28 40    2
    D   0  3 24     4 33 45    2
    D   0  3 26     4 28  1    2
    D   0  3 27     4  2 25    2
    F   0  3 29     4  4  4    2
    D   0  3 31     4 33  1    2
    D   0  3 32     4  2 30    2
    F   0  3 34     4  4  4    2
    D   0  3 36     4 38  1    2
    D   0  3 37     4  2 35    2
    F   0  3 39     4  4  4    2
    D   0  3 41     4 43  1    2
    D   0  3 42     4  2 40    2
    F   0  3 44     4  4  4    2
    D   0  3 46     4 48  1    2
    D   0  3 47     4  2 45    2
    F   0  3 49     4  4  4    2

