# Exact real spectrum and variance bounds for nonedge matchings

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Write the matching map of Study 632 as an integer matrix M with rows indexed by edges and columns by nonedges. We show its row Gram matrix has four eigenvalues and full real rank, yet reduces to zero modulo two. This gives variance control from nonedge Petersen counts to edge occurrences.

## 1   Rows and columns

Suppose X has parameters (3250,57,0,1). For a nonedge xy mark its 56 matching edges after removing the common neighbour. At a fixed edge uv choose x adjacent to u other than v and y adjacent to v other than u. They are nonadjacent and adjacency specifies their respective sides. Thus every row has 3136 ones.

    92625*3136 = 5187000*56

## 2   Intersecting rows

A column is a matching, so incident edges never occur together. Disjoint matching edges also have no adjacency between their endpoints. Points on the same side share a root and cannot be adjacent. Extra cross adjacency contradicts uniqueness of the matching.

Conversely let uv and wz be disjoint with no edges between them. Take the centres x of u,w and y of v,z. Coincidence gives a triangle and adjacency gives a quadrangle on x,u,v,y. Neither centre is among the original vertices. Both edges therefore occur in the matching of xy.

Swapping w and z gives a second column. These columns differ since a column and endpoint u determine which other endpoint is on its side. The two assignments exhaust all choices.

## 3   A line graph polynomial

Let L be adjacency of the line graph with vertices the host edges and adjacency given by incidence. Each has 112 neighbours. Adjacent vertices have 55 common neighbours since X has no triangles. A pair at distance two has just one intermediary since two would force a triangle or quadrangle.

Write L2 for the distance-two indicator and R for the remaining distinct pairs. Section 2 and two-step counting give

    L^2 = 112I+55L+L2        R = J+111I+54L-L^2
    M M^T = 3136I+2R = 3358I+108L-2L^2+2J

All row inner products are even. The integral identity retains information invisible modulo two.

## 4   All multiplicities

Let B be unoriented vertex-edge incidence. Its products are 57I plus A and 2I plus L. The spectrum of the former follows from Study 628 and contains no zero. Nonzero spectra agree since B and its transpose invert each other up to scaling on corresponding eigenspaces.

Thus L has eigenvalues 112, 62, 47 and negative two with multiplicities one, 1729, 1520 and 89375. Include twice J on the constants. In that order the Gram eigenvalues are

    175616         2366         4016         3134

All are positive, so M has full row rank over the reals. For any real edge vector y its minimum norm preimage is the transpose of M applied to the inverse Gram operator on y. This lies in the row space and is orthogonal to any difference of preimages, which lies in the kernel.

## 5   Variance of Petersen occurrences

Let p count copies per nonedge and q per edge. Each matching for a nonedge of a copy has two internal and 54 external edges. An internal edge allows two choices of a neighbour on either side in the copy, so it is counted by four matchings. Let h count the external graph occurrences of Study 631 over the integers. Then

    M p = 4q+h        sum p = 30P        sum (4q+h) = 1680P

Use subscript zero to centre each vector at its own mean. Constant row and column sums ensure that centring commutes with the map. The largest squared singular value away from constants is 4016, giving

    sum (4q_0+h_0)^2 <= 4016 sum p_0^2

The number 2366 is not a lower coefficient for arbitrary column vectors because the larger column dimension leaves a nontrivial kernel. The lower bound holds after orthogonal projection of p onto the row space.

## 6   Numerical checks

The program constructs row supports in the degree-three and degree-seven graphs and compares every row pair. It computes four traces from the large spectral data. Lean checks line graph coefficients, multiplicities, trace, spectral interval and binary cancellation. The text proves row intersections, spectral transfer and the variance application.

## A   Row intersections    d = 3

Per edge, self weight, counts of zero and double intersections, final row sum.

       x   y   wt  zero   two    sum
       0   7     4    12     2      8
       0   8     4    12     2      8
       0   9     4    12     2      8
       1   5     4    12     2      8
       1   6     4    12     2      8
       1   9     4    12     2      8
       2   4     4    12     2      8
       2   6     4    12     2      8
       2   8     4    12     2      8
       3   4     4    12     2      8
       3   5     4    12     2      8
       3   7     4    12     2      8
       4   9     4    12     2      8
       5   8     4    12     2      8
       6   7     4    12     2      8

## A   Row intersections    d = 7

Per edge, self weight, counts of zero and double intersections, final row sum.

       x   y   wt  zero   two    sum
       0   1    36    84    90    216
       0   4    36    84    90    216
       0  25    36    84    90    216
       0  30    36    84    90    216
       0  35    36    84    90    216
       0  40    36    84    90    216
       0  45    36    84    90    216
       1   2    36    84    90    216
       1  26    36    84    90    216
       1  31    36    84    90    216
       1  36    36    84    90    216
       1  41    36    84    90    216
       1  46    36    84    90    216
       2   3    36    84    90    216
       2  27    36    84    90    216
       2  32    36    84    90    216
       2  37    36    84    90    216
       2  42    36    84    90    216
       2  47    36    84    90    216
       3   4    36    84    90    216
       3  28    36    84    90    216
       3  33    36    84    90    216
       3  38    36    84    90    216
       3  43    36    84    90    216
       3  48    36    84    90    216
       4  29    36    84    90    216
       4  34    36    84    90    216
       4  39    36    84    90    216
       4  44    36    84    90    216
       4  49    36    84    90    216
       5   6    36    84    90    216
       5   9    36    84    90    216
       5  25    36    84    90    216
       5  31    36    84    90    216
       5  37    36    84    90    216
       5  43    36    84    90    216
       5  49    36    84    90    216
       6   7    36    84    90    216
       6  26    36    84    90    216
       6  32    36    84    90    216
       6  38    36    84    90    216
       6  44    36    84    90    216
       6  45    36    84    90    216
       7   8    36    84    90    216
       7  27    36    84    90    216
       7  33    36    84    90    216
       7  39    36    84    90    216
       7  40    36    84    90    216
       7  46    36    84    90    216
       8   9    36    84    90    216
       8  28    36    84    90    216
       8  34    36    84    90    216
       8  35    36    84    90    216
       8  41    36    84    90    216
       8  47    36    84    90    216
       9  29    36    84    90    216
       9  30    36    84    90    216
       9  36    36    84    90    216
       9  42    36    84    90    216
       9  48    36    84    90    216
      10  11    36    84    90    216
      10  14    36    84    90    216
      10  25    36    84    90    216
      10  32    36    84    90    216
      10  39    36    84    90    216
      10  41    36    84    90    216
      10  48    36    84    90    216
      11  12    36    84    90    216
      11  26    36    84    90    216
      11  33    36    84    90    216
      11  35    36    84    90    216
      11  42    36    84    90    216
      11  49    36    84    90    216
      12  13    36    84    90    216
      12  27    36    84    90    216
      12  34    36    84    90    216
      12  36    36    84    90    216
      12  43    36    84    90    216
      12  45    36    84    90    216
      13  14    36    84    90    216
      13  28    36    84    90    216
      13  30    36    84    90    216
      13  37    36    84    90    216
      13  44    36    84    90    216
      13  46    36    84    90    216
      14  29    36    84    90    216
      14  31    36    84    90    216
      14  38    36    84    90    216
      14  40    36    84    90    216
      14  47    36    84    90    216
      15  16    36    84    90    216
      15  19    36    84    90    216
      15  25    36    84    90    216
      15  33    36    84    90    216
      15  36    36    84    90    216
      15  44    36    84    90    216
      15  47    36    84    90    216
      16  17    36    84    90    216
      16  26    36    84    90    216
      16  34    36    84    90    216
      16  37    36    84    90    216
      16  40    36    84    90    216
      16  48    36    84    90    216
      17  18    36    84    90    216
      17  27    36    84    90    216
      17  30    36    84    90    216
      17  38    36    84    90    216
      17  41    36    84    90    216
      17  49    36    84    90    216
      18  19    36    84    90    216
      18  28    36    84    90    216
      18  31    36    84    90    216
      18  39    36    84    90    216
      18  42    36    84    90    216
      18  45    36    84    90    216
      19  29    36    84    90    216
      19  32    36    84    90    216
      19  35    36    84    90    216
      19  43    36    84    90    216
      19  46    36    84    90    216
      20  21    36    84    90    216
      20  24    36    84    90    216
      20  25    36    84    90    216
      20  34    36    84    90    216
      20  38    36    84    90    216
      20  42    36    84    90    216
      20  46    36    84    90    216
      21  22    36    84    90    216
      21  26    36    84    90    216
      21  30    36    84    90    216
      21  39    36    84    90    216
      21  43    36    84    90    216
      21  47    36    84    90    216
      22  23    36    84    90    216
      22  27    36    84    90    216
      22  31    36    84    90    216
      22  35    36    84    90    216
      22  44    36    84    90    216
      22  48    36    84    90    216
      23  24    36    84    90    216
      23  28    36    84    90    216
      23  32    36    84    90    216
      23  36    36    84    90    216
      23  40    36    84    90    216
      23  49    36    84    90    216
      24  29    36    84    90    216
      24  33    36    84    90    216
      24  37    36    84    90    216
      24  41    36    84    90    216
      24  45    36    84    90    216
      25  27    36    84    90    216
      25  28    36    84    90    216
      26  28    36    84    90    216
      26  29    36    84    90    216
      27  29    36    84    90    216
      30  32    36    84    90    216
      30  33    36    84    90    216
      31  33    36    84    90    216
      31  34    36    84    90    216
      32  34    36    84    90    216
      35  37    36    84    90    216
      35  38    36    84    90    216
      36  38    36    84    90    216
      36  39    36    84    90    216
      37  39    36    84    90    216
      40  42    36    84    90    216
      40  43    36    84    90    216
      41  43    36    84    90    216
      41  44    36    84    90    216
      42  44    36    84    90    216
      45  47    36    84    90    216
      45  48    36    84    90    216
      46  48    36    84    90    216
      46  49    36    84    90    216
      47  49    36    84    90    216

## B   Quadratic evaluation

Stars are line-graph spectral points. Add 185250 on constants. Other rows are polynomial check values only.

        v     54v    v^2     far    gram
    *  -2   -108      4      -1    3134
    *  47   2538   2209     440    4016
    *  62   3348   3844    -385    2366
    * 112   6048  12544   -6385   -9634

