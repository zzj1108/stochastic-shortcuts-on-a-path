# Cancellation of three full matchings and complementary exceptions

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

The edge test of Study 631 uses three sets of private neighbours per exceptional separated triple. We give an equivalent algorithm storing only nonedge data, prove that the complementary choice of exceptions works as well and recover transport cycle lengths from the 162 edges.

## 1   A linear map

Assign an unoriented edge set M(xy) to each nonedge xy in the hypothetical degree-57 Moore graph. It consists of the 56 matching edges between neighbourhoods after removing the centre. Write Psi for the map taking sets of nonedges to symmetric differences of these matchings. Linearity over the binary field follows by counting each edge separately.

Fix a separated triple x,y,z with centres a,b,c of xy,yz,xz. Write x' for the centre of x and its hexagon opposite b and use analogous notation at the other points. Removing the two cycle neighbours and this centre leaves 54 private neighbours at each original point.

## 2   The deleted edges occur twice

In M(xy) the vertex c pairs with y' and x' pairs with b, since these are adjacent pairs. The other 54 edges match the two private sets. Rotation gives the remaining deletions.

    xy : c y' , b x'        yz : a z' , c y'        xz : b x' , a z'

The private matchings share no edges and the three deleted edges occur twice each. Hence the degree-two graph of Study 631 is precisely the symmetric difference of the three full matchings. Denote it by L(x,y,z).

## 3   Reading the exception label from cycle lengths

Follow the matches along x,y,z,x. Starting from a private neighbour of x returns to that group every three steps, by the composed neighbourhood transports. The groups are disjoint, so an orbit of return length l gives a simple cycle of length 3l. Conversely every component arises this way since each vertex has exactly one neighbour on either side.

The three deleted positions really are fixed. The letter a goes through a and z' back to a, c through y' and c back to c, and x' through b twice back to x'. Any further fixed position would give a triangle, so l is at least two.

Transpositions therefore count six-cycle components. Longer even cycles count components divisible by six and of length at least twelve. An even number of the latter places the triple in D, including zero such components.

## 4   Total appearances of an edge

Fix an edge uv. For an occurrence in L let u and v be private to x and y respectively. Choose x adjacent to u other than v and y adjacent to v other than u. They are nonadjacent or a quadrangle results. Privacy makes these positions unique for each occurrence.

There are 3080 separated choices for z. Exclude neighbours of u or v. On the u side removing x and v leaves 55 points. None is adjacent to x, y or the centre a of xy, by absence of triangles, uniqueness of a common neighbour and absence of quadrangles respectively. The other side has the same size and the two sets are disjoint.

These exclusions suffice. If u touches the opposite b, then b is adjacent to y and uniqueness of the centre of u,y gives b equal to v. Thus z touches v. If u itself centres xz then z touches u. Girth rules out the other cycle contacts. The argument for v is symmetric.

    multiplicity(uv) = 56^2 (3080-110) = 9313920

## 5   Two inputs to the vanishing test

The total multiplicity is even, so the symmetric difference of all L is empty. Summing over D alone or its complement alone yields the same G. If one type dominates, the other can be used.

Toggle the three pairs of each selected triple to form a nonedge set R. Section 2 gives G equal to Psi(R). By Study 631 a nonempty G forces a Petersen copy. Nonempty R alone has not been shown sufficient.

## 6   Edgewise and triplewise verification

On the degree-seven Moore graph the program compares the full-matching difference with the induced private edges for all 10500 separated triples. Every return is a four-cycle. Independent enumeration from both ends gives 720 occurrences per edge, matching accumulation.

Lean checks cancellation of deletions, orbit divisibility, list lengths and edge multiplicity arithmetic. The text proves the matching and orbit correspondences and completeness of the exclusions.

## A   Three matching steps

Separated choices starting at zero with second point below six. Last column gives orbit lengths on return.

      x   y   z    a    b    c    type
      0   2   5    1   37   25     4
      0   2   6    1   32   45     4
      0   2   7    1   27   40     4
      0   2   8    1   47   35     4
      0   2   9    1   42   30     4
      0   2  10    1   32   25     4
      0   2  11    1   42   35     4
      0   2  12    1   27   45     4
      0   2  13    1   37   30     4
      0   2  14    1   47   40     4
      0   2  15    1   47   25     4
      0   2  16    1   37   40     4
      0   2  17    1   27   30     4
      0   2  18    1   42   45     4
      0   2  19    1   32   35     4
      0   2  20    1   42   25     4
      0   2  21    1   47   30     4
      0   2  22    1   27   35     4
      0   2  23    1   32   40     4
      0   2  24    1   37   45     4
      0   2  28    1    3   25     4
      0   2  29    1   27    4     4
      0   2  33    1    3   30     4
      0   2  34    1   32    4     4
      0   2  38    1    3   35     4
      0   2  39    1   37    4     4
      0   2  43    1    3   40     4
      0   2  44    1   42    4     4
      0   2  48    1    3   45     4
      0   2  49    1   47    4     4
      0   3   5    4   43   25     4
      0   3   6    4   38   45     4
      0   3   7    4   33   40     4
      0   3   8    4   28   35     4
      0   3   9    4   48   30     4
      0   3  10    4   48   25     4
      0   3  11    4   33   35     4
      0   3  12    4   43   45     4
      0   3  13    4   28   30     4
      0   3  14    4   38   40     4
      0   3  15    4   33   25     4
      0   3  16    4   48   40     4
      0   3  17    4   38   30     4
      0   3  18    4   28   45     4
      0   3  19    4   43   35     4
      0   3  20    4   38   25     4
      0   3  21    4   43   30     4
      0   3  22    4   48   35     4
      0   3  23    4   28   40     4
      0   3  24    4   33   45     4
      0   3  26    4   28    1     4
      0   3  27    4    2   25     4
      0   3  31    4   33    1     4
      0   3  32    4    2   30     4
      0   3  36    4   38    1     4
      0   3  37    4    2   35     4
      0   3  41    4   43    1     4
      0   3  42    4    2   40     4
      0   3  46    4   48    1     4
      0   3  47    4    2   45     4
      0   5   7   25    6   40     4
      0   5   8   25    9   35     4
      0   5  11   25   49   35     4
      0   5  12   25   43   45     4
      0   5  13   25   37   30     4
      0   5  14   25   31   40     4
      0   5  16   25   37   40     4
      0   5  17   25   49   30     4
      0   5  18   25   31   45     4
      0   5  19   25   43   35     4
      0   5  21   25   43   30     4
      0   5  22   25   31   35     4
      0   5  23   25   49   40     4
      0   5  24   25   37   45     4
      0   5  26   25    6    1     4
      0   5  29   25    9    4     4
      0   5  32   25    6   30     4
      0   5  33   25   31   30     4
      0   5  34   25   31    4     4
      0   5  36   25    9    1     4
      0   5  38   25    6   35     4
      0   5  39   25   37    4     4
      0   5  41   25   43    1     4
      0   5  42   25    9   40     4
      0   5  44   25    6    4     4
      0   5  46   25   49    1     4
      0   5  47   25   49   45     4
      0   5  48   25    9   45     4

## B   Two edge counts

First accumulate triples, then choose two points from an edge and remove forbidden vertices directly.

      i   j   direct    reverse
      0   1      720       720
      0   4      720       720
      0  25      720       720
      0  30      720       720
      0  35      720       720
      0  40      720       720
      0  45      720       720
      1   2      720       720
      1  26      720       720
      1  31      720       720
      1  36      720       720
      1  41      720       720
      1  46      720       720
      2   3      720       720
      2  27      720       720
      2  32      720       720
      2  37      720       720
      2  42      720       720
      2  47      720       720
      3   4      720       720
      3  28      720       720
      3  33      720       720
      3  38      720       720
      3  43      720       720
      3  48      720       720
      4  29      720       720
      4  34      720       720
      4  39      720       720
      4  44      720       720
      4  49      720       720
      5   6      720       720
      5   9      720       720
      5  25      720       720
      5  31      720       720
      5  37      720       720
      5  43      720       720
      5  49      720       720
      6   7      720       720
      6  26      720       720
      6  32      720       720
      6  38      720       720
      6  44      720       720
      6  45      720       720
      7   8      720       720
      7  27      720       720
      7  33      720       720
      7  39      720       720
      7  40      720       720
      7  46      720       720
      8   9      720       720
      8  28      720       720
      8  34      720       720
      8  35      720       720
      8  41      720       720
      8  47      720       720
      9  29      720       720
      9  30      720       720
      9  36      720       720
      9  42      720       720
      9  48      720       720
     10  11      720       720
     10  14      720       720
     10  25      720       720
     10  32      720       720
     10  39      720       720
     10  41      720       720
     10  48      720       720
     11  12      720       720
     11  26      720       720
     11  33      720       720
     11  35      720       720
     11  42      720       720
     11  49      720       720
     12  13      720       720
     12  27      720       720
     12  34      720       720
     12  36      720       720
     12  43      720       720
     12  45      720       720
     13  14      720       720
     13  28      720       720
     13  30      720       720
     13  37      720       720
     13  44      720       720
     13  46      720       720
     14  29      720       720
     14  31      720       720
     14  38      720       720
     14  40      720       720
     14  47      720       720
     15  16      720       720
     15  19      720       720
     15  25      720       720
     15  33      720       720
     15  36      720       720
     15  44      720       720
     15  47      720       720
     16  17      720       720
     16  26      720       720
     16  34      720       720
     16  37      720       720
     16  40      720       720
     16  48      720       720
     17  18      720       720
     17  27      720       720
     17  30      720       720
     17  38      720       720
     17  41      720       720
     17  49      720       720
     18  19      720       720
     18  28      720       720
     18  31      720       720
     18  39      720       720
     18  42      720       720
     18  45      720       720
     19  29      720       720
     19  32      720       720
     19  35      720       720
     19  43      720       720
     19  46      720       720
     20  21      720       720
     20  24      720       720
     20  25      720       720
     20  34      720       720
     20  38      720       720
     20  42      720       720
     20  46      720       720
     21  22      720       720
     21  26      720       720
     21  30      720       720
     21  39      720       720
     21  43      720       720
     21  47      720       720
     22  23      720       720
     22  27      720       720
     22  31      720       720
     22  35      720       720
     22  44      720       720
     22  48      720       720
     23  24      720       720
     23  28      720       720
     23  32      720       720
     23  36      720       720
     23  40      720       720
     23  49      720       720
     24  29      720       720
     24  33      720       720
     24  37      720       720
     24  41      720       720
     24  45      720       720
     25  27      720       720
     25  28      720       720
     26  28      720       720
     26  29      720       720
     27  29      720       720
     30  32      720       720
     30  33      720       720
     31  33      720       720
     31  34      720       720
     32  34      720       720
     35  37      720       720
     35  38      720       720
     36  38      720       720
     36  39      720       720
     37  39      720       720
     40  42      720       720
     40  43      720       720
     41  43      720       720
     41  44      720       720
     42  44      720       720
     45  47      720       720
     45  48      720       720
     46  48      720       720
     46  49      720       720
     47  49      720       720

