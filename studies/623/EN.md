# Pentagon parity on every two-edge path from transport across roots

Zijia Zhang · 2026-12-28 · Working paper. Research, writing and formalization assisted by ChatGPT.

Revision 2. Study 622 left one uniform hexagon excess among arbitrary edge signings. For the signing from neighbourhood matchings even this last possibility disappears if all concurrent transports are odd. The proof gives an entrywise formula allowing mixed concurrent signs.

## 1   Definitions and result

Let X be a simple graph with parameters (3250,57,0,1). Write A for adjacency, J for the all-ones matrix, W for the indicator of distinct nonadjacent pairs. All matrix operations are binary. For a nonedge ij write o for its unique common neighbour. Call the unoriented two-edge path i,o,j an angle.

Choose orders on neighbourhoods. The matching from i to j fixes o and pairs the other points along edges. Let b be its parity bit, zero on edges and the diagonal. Transport on concurrent i,j,t has bit equal to the sum of three b entries. At ij let C count modulo two how many of the other 55 points give odd transport. Set it to zero elsewhere.

Define D at oi by the row sum of b at i inside the neighbourhood of o, with support on directed edges. Mark negative edges by ones of B. Let m(i,j) count negative pentagons through the angle. Our main formula is

    B = D + D^T        m(i,j) = (C + AC + CA)(i,j)   mod 2

## 2   Two parity equations

Sum the triangle transports inside a neighbourhood. A specified nonedge occurs 55 times. Restoring the omitted endpoint term in each of the other two sums adds it twice. Uniqueness of the centre gives a matrix equation on the whole graph. The two-step terms vanish on edges by absence of triangles and cancel on the diagonal.

    b = C + AD + D^T A

The second relation is the Latin square identity of Study 352, Sections 3 and 4. To specify the hypotheses, along oj take the 56 remaining neighbours on each side as rows and columns. A cell is the centre of its row and column labels. Match a cell from row i into the current row and read its target column as symbol, using the identity on row i.

Rows are permutations. A collision at fixed input column would give two paths of length two from the original cell to the target label or a triangle. Thus columns are permutations as well. The parity sum of rows, columns and symbol permutations equals the parity of coordinate exchange, namely 1540 modulo two.

Rows sum to C. With column x fixed let w be the centre of i and x. The column map transports along o,w,j followed by one exchange. For fixed symbol x the route is o,x,i,j. Order corrections from deleting one position and the extra exchange are repeated 56 times. As w runs through the other neighbours of i this yields the following equation, with its last two terms correcting edge entries.

    C = Ab + bA + DA + AD^T + D + D^T

## 3   Eliminating neighbourhood orders

Substitute the first equation in the second. Since the square of A is A plus J, the two squared terms become AD plus JD and its transpose. Each row of D sums to zero because every off-diagonal term of a local symmetric matrix occurs twice. Consequently JD equals JB, and likewise after transposition.

    C + AC + CA = B + AB + BA + ABA + JB + BJ

Reordering a neighbourhood changes b on incident nonedges but preserves C by the triangle definition. The sum on the right is therefore independent of orders. One can also check directly that changing the parity of order i switches B at the closed neighbourhood of i.

## 4   Pentagon interpretation

Fix the angle i,o,j. After removing o label the two sets of neighbours by x and y in matched order. The 56 matched pairs give exactly the pentagons. Each fixed edge is used 56 times and disappears modulo two. The middle edges sum to entry ij of ABA, since a three-step walk from i to j cannot reverse or meet o internally.

The outer bundles contribute the sum of negative degrees at the endpoints less the two edges through o. In the binary field this is the entry of JB plus BJ plus AB plus BA. Since B itself vanishes here, the main formula follows.

## 5   Consequences of all odd transports

If all concurrent transports are odd then C=W. As W is a polynomial in A it commutes with A. Hence m is odd at every angle.

Correction. We withdraw the earlier identification in Section 5 of one alternating transport with the full hexagon sign. The revised Study 621 gives the following identity with d the row sums of b. Write L for B switched by d.

    L(ou) = B(ou)+d(o)+d(u)      e(uv) = 1+L(ou)+L(ov) mod 2

If e has constant parity, adding around three neighbours forces this parity to be odd. Then all incident L values agree at every vertex and connectivity makes L constant. Switching preserves pentagon signs, so m is zero or 56, a contradiction. Even the parity of e cannot be uniform.

## 6   Controls and coverage

At degrees 3 and 7 the Latin order is d minus one and coordinate exchange is odd. Add W to the second identity and thus add one on nonedges in the main formula. The program builds the disjointness graph of two-subsets and the modular construction with two sets of five pentagons. It verifies every common-neighbour count before computing matching permutations and pentagon products.

Both small graphs give C equal to one on nonedges and identically zero m. Omitting the correction would fail. The appendices give entrywise checks at the first eight centres and summaries for every centre. Lean checks component arithmetic in elimination, outer corrections and parity incompatibility. The Latin square, matrix interpretation and switching argument are written arguments.

## A   Small graph    d = 3

Rows grouped by centre. The final column comes from direct pentagon enumeration.

       i   j   o     b   C    AC    CA    m
       7   8   0     1   1     2     2    0
       7   9   0     1   1     2     2    0
       8   9   0     1   1     2     2    0
       5   6   1     1   1     2     2    0
       5   9   1     0   1     2     2    0
       6   9   1     0   1     2     2    0
       4   6   2     0   1     2     2    0
       4   8   2     0   1     2     2    0
       6   8   2     1   1     2     2    0
       4   5   3     1   1     2     2    0
       4   7   3     1   1     2     2    0
       5   7   3     1   1     2     2    0
       2   3   4     1   1     2     2    0
       2   9   4     1   1     2     2    0
       3   9   4     1   1     2     2    0
       1   3   5     0   1     2     2    0
       1   8   5     1   1     2     2    0
       3   8   5     0   1     2     2    0
       1   2   6     1   1     2     2    0
       1   7   6     0   1     2     2    0
       2   7   6     0   1     2     2    0
       0   3   7     1   1     2     2    0
       0   6   7     1   1     2     2    0
       3   6   7     1   1     2     2    0

## B   Centre totals    d = 3

Marked pairs and first five bins of negative pentagon counts per centre.

      z size marks m=0    1    2    3     4
      0    3     3    3    0    0    0     0
      1    3     3    3    0    0    0     0
      2    3     3    3    0    0    0     0
      3    3     3    3    0    0    0     0
      4    3     3    3    0    0    0     0
      5    3     3    3    0    0    0     0
      6    3     3    3    0    0    0     0
      7    3     3    3    0    0    0     0
      8    3     3    3    0    0    0     0
      9    3     3    3    0    0    0     0

## A   Small graph    d = 7

Rows grouped by centre. The final column comes from direct pentagon enumeration.

       i   j   o     b   C    AC    CA    m
       1   4   0     0   1     6     6    0
       1  25   0     1   1     6     6    0
       1  30   0     1   1     6     6    0
       1  35   0     1   1     6     6    0
       1  40   0     1   1     6     6    0
       1  45   0     1   1     6     6    0
       4  25   0     0   1     6     6    0
       4  30   0     0   1     6     6    0
       4  35   0     0   1     6     6    0
       4  40   0     0   1     6     6    0
       4  45   0     0   1     6     6    0
      25  30   0     1   1     6     6    0
      25  35   0     1   1     6     6    0
      25  40   0     1   1     6     6    0
      25  45   0     1   1     6     6    0
      30  35   0     1   1     6     6    0
      30  40   0     1   1     6     6    0
      30  45   0     1   1     6     6    0
      35  40   0     1   1     6     6    0
      35  45   0     1   1     6     6    0
      40  45   0     1   1     6     6    0
       0   2   1     0   1     6     6    0
       0  26   1     0   1     6     6    0
       0  31   1     0   1     6     6    0
       0  36   1     0   1     6     6    0
       0  41   1     0   1     6     6    0
       0  46   1     0   1     6     6    0
       2  26   1     1   1     6     6    0
       2  31   1     1   1     6     6    0
       2  36   1     1   1     6     6    0
       2  41   1     1   1     6     6    0
       2  46   1     1   1     6     6    0
      26  31   1     1   1     6     6    0
      26  36   1     1   1     6     6    0
      26  41   1     1   1     6     6    0
      26  46   1     1   1     6     6    0
      31  36   1     1   1     6     6    0
      31  41   1     1   1     6     6    0
      31  46   1     1   1     6     6    0
      36  41   1     1   1     6     6    0
      36  46   1     1   1     6     6    0
      41  46   1     1   1     6     6    0
       1   3   2     1   1     6     6    0
       1  27   2     0   1     6     6    0
       1  32   2     0   1     6     6    0
       1  37   2     0   1     6     6    0
       1  42   2     0   1     6     6    0
       1  47   2     0   1     6     6    0
       3  27   2     0   1     6     6    0
       3  32   2     0   1     6     6    0
       3  37   2     0   1     6     6    0
       3  42   2     0   1     6     6    0
       3  47   2     0   1     6     6    0
      27  32   2     1   1     6     6    0
      27  37   2     1   1     6     6    0
      27  42   2     1   1     6     6    0
      27  47   2     1   1     6     6    0
      32  37   2     1   1     6     6    0
      32  42   2     1   1     6     6    0
      32  47   2     1   1     6     6    0
      37  42   2     1   1     6     6    0
      37  47   2     1   1     6     6    0
      42  47   2     1   1     6     6    0
       2   4   3     0   1     6     6    0
       2  28   3     1   1     6     6    0
       2  33   3     1   1     6     6    0
       2  38   3     1   1     6     6    0
       2  43   3     1   1     6     6    0
       2  48   3     1   1     6     6    0
       4  28   3     0   1     6     6    0
       4  33   3     0   1     6     6    0
       4  38   3     0   1     6     6    0
       4  43   3     0   1     6     6    0
       4  48   3     0   1     6     6    0
      28  33   3     1   1     6     6    0
      28  38   3     1   1     6     6    0
      28  43   3     1   1     6     6    0
      28  48   3     1   1     6     6    0
      33  38   3     1   1     6     6    0
      33  43   3     1   1     6     6    0
      33  48   3     1   1     6     6    0
      38  43   3     1   1     6     6    0
      38  48   3     1   1     6     6    0
      43  48   3     1   1     6     6    0
       0   3   4     0   1     6     6    0
       0  29   4     0   1     6     6    0
       0  34   4     0   1     6     6    0
       0  39   4     0   1     6     6    0
       0  44   4     0   1     6     6    0
       0  49   4     0   1     6     6    0
       3  29   4     1   1     6     6    0
       3  34   4     1   1     6     6    0
       3  39   4     1   1     6     6    0
       3  44   4     1   1     6     6    0
       3  49   4     1   1     6     6    0
      29  34   4     1   1     6     6    0
      29  39   4     1   1     6     6    0
      29  44   4     1   1     6     6    0
      29  49   4     1   1     6     6    0
      34  39   4     1   1     6     6    0
      34  44   4     1   1     6     6    0
      34  49   4     1   1     6     6    0
      39  44   4     1   1     6     6    0
      39  49   4     1   1     6     6    0
      44  49   4     1   1     6     6    0
       6   9   5     0   1     6     6    0
       6  25   5     1   1     6     6    0
       6  31   5     1   1     6     6    0
       6  37   5     0   1     6     6    0
       6  43   5     1   1     6     6    0
       6  49   5     1   1     6     6    0
       9  25   5     0   1     6     6    0
       9  31   5     0   1     6     6    0
       9  37   5     1   1     6     6    0
       9  43   5     0   1     6     6    0
       9  49   5     0   1     6     6    0
      25  31   5     1   1     6     6    0
      25  37   5     0   1     6     6    0
      25  43   5     1   1     6     6    0
      25  49   5     1   1     6     6    0
      31  37   5     0   1     6     6    0
      31  43   5     1   1     6     6    0
      31  49   5     1   1     6     6    0
      37  43   5     0   1     6     6    0
      37  49   5     0   1     6     6    0
      43  49   5     1   1     6     6    0
       5   7   6     0   1     6     6    0
       5  26   6     0   1     6     6    0
       5  32   6     1   1     6     6    0
       5  38   6     0   1     6     6    0
       5  44   6     0   1     6     6    0
       5  45   6     0   1     6     6    0
       7  26   6     1   1     6     6    0
       7  32   6     0   1     6     6    0
       7  38   6     1   1     6     6    0
       7  44   6     1   1     6     6    0
       7  45   6     1   1     6     6    0
      26  32   6     0   1     6     6    0
      26  38   6     1   1     6     6    0
      26  44   6     1   1     6     6    0
      26  45   6     1   1     6     6    0
      32  38   6     0   1     6     6    0
      32  44   6     0   1     6     6    0
      32  45   6     0   1     6     6    0
      38  44   6     1   1     6     6    0
      38  45   6     1   1     6     6    0
      44  45   6     1   1     6     6    0
       6   8   7     1   1     6     6    0
       6  27   7     0   1     6     6    0
       6  33   7     1   1     6     6    0
       6  39   7     1   1     6     6    0
       6  40   7     1   1     6     6    0
       6  46   7     1   1     6     6    0
       8  27   7     0   1     6     6    0
       8  33   7     1   1     6     6    0
       8  39   7     1   1     6     6    0
       8  40   7     1   1     6     6    0
       8  46   7     1   1     6     6    0
      27  33   7     0   1     6     6    0
      27  39   7     0   1     6     6    0
      27  40   7     0   1     6     6    0
      27  46   7     0   1     6     6    0
      33  39   7     1   1     6     6    0
      33  40   7     1   1     6     6    0
      33  46   7     1   1     6     6    0
      39  40   7     1   1     6     6    0
      39  46   7     1   1     6     6    0
      40  46   7     1   1     6     6    0

## B   Centre totals    d = 7

Marked pairs and first five bins of negative pentagon counts per centre.

      z size marks m=0    1    2    3     4
      0   21    21   21    0    0    0     0
      1   21    21   21    0    0    0     0
      2   21    21   21    0    0    0     0
      3   21    21   21    0    0    0     0
      4   21    21   21    0    0    0     0
      5   21    21   21    0    0    0     0
      6   21    21   21    0    0    0     0
      7   21    21   21    0    0    0     0
      8   21    21   21    0    0    0     0
      9   21    21   21    0    0    0     0
     10   21    21   21    0    0    0     0
     11   21    21   21    0    0    0     0
     12   21    21   21    0    0    0     0
     13   21    21   21    0    0    0     0
     14   21    21   21    0    0    0     0
     15   21    21   21    0    0    0     0
     16   21    21   21    0    0    0     0
     17   21    21   21    0    0    0     0
     18   21    21   21    0    0    0     0
     19   21    21   21    0    0    0     0
     20   21    21   21    0    0    0     0
     21   21    21   21    0    0    0     0
     22   21    21   21    0    0    0     0
     23   21    21   21    0    0    0     0
     24   21    21   21    0    0    0     0
     25   21    21   21    0    0    0     0
     26   21    21   21    0    0    0     0
     27   21    21   21    0    0    0     0
     28   21    21   21    0    0    0     0
     29   21    21   21    0    0    0     0
     30   21    21   21    0    0    0     0
     31   21    21   21    0    0    0     0
     32   21    21   21    0    0    0     0
     33   21    21   21    0    0    0     0
     34   21    21   21    0    0    0     0
     35   21    21   21    0    0    0     0
     36   21    21   21    0    0    0     0
     37   21    21   21    0    0    0     0
     38   21    21   21    0    0    0     0
     39   21    21   21    0    0    0     0
     40   21    21   21    0    0    0     0
     41   21    21   21    0    0    0     0
     42   21    21   21    0    0    0     0
     43   21    21   21    0    0    0     0
     44   21    21   21    0    0    0     0
     45   21    21   21    0    0    0     0
     46   21    21   21    0    0    0     0
     47   21    21   21    0    0    0     0
     48   21    21   21    0    0    0     0
     49   21    21   21    0    0    0     0

