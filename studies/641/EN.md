# A triangle obstruction for Petersen rectangles and local multiplicity bounds

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a simple graph with parameters (3250,57,0,1), assume each nonedge belongs to an even number of Petersen copies. Every edge used in a copy then occurs at least four times and each used vertex at least six times. With the support theorem of Study 639, arraywise swap balance and even nonedge multiplicity together give at least 35 copies.

## 1   Two separate premises

Copies are counted once per induced vertex set. Let P be their number and Z the parity matrix of nonedge copy counts p. The even case of Study 640 means zero Z. Another condition equates total transpositions T and the number e of even permutations among separated transports at every nonedge. The former restricts overlaps. The latter connects permutation lengths and signs.

Initially assume only zero Z. Without copies the local conclusions hold vacuously. The last step alone uses Study 639 to rule out that possibility under balance.

## 2   Both sides of an edge

Fix an edge uv. Let X and Y be the neighbours on the u and v sides respectively after removing the opposite endpoint. Both have 56 points. For x in X and y in Y adjacency would create a quadrangle. Write w(x,y) for their unique centre. Coincident cells in different rows or columns would supply a second common neighbour to two row or column labels.

A copy through uv chooses two row labels and two column labels. Diameter two puts all four cells in the copy. Together with the endpoints and labels these account for ten vertices. A cell already has its two labels as neighbours. Its third must be the opposite corner since an edge in one row or column gives a triangle.

Conversely, if both diagonal edges occur the ten vertices contain all Petersen edges. Any extra edge closes a two-step path to a triangle. This gives a bijection with rectangles having both diagonals.

## 3   Excluding multiplicities one through three

Usage of row x counts copies through nonedge xv because each contains the centre u and edge uv. The same holds for columns. All usages are even. Write m for the number of copies through uv.

One is impossible. At two the two rectangles must agree on both pairs and thus coincide. At three each used label occurs twice. There are exactly three rows and columns, and each label is omitted by a unique rectangle.

Number both sides by the rectangles omitting them. For any distinct i,j the remaining rectangle uses those rows and those columns, forcing the edge

    w(i,i) -- w(j,j)

The three diagonal cells are pairwise adjacent, contradicting triangle freeness. This uses actual cell adjacency. Row and column sums alone allow multiplicity three.

## 4   Passing to vertices

Let Y0 be the union of the copies with degree d(x) and vertex multiplicity t(x). Each copy gives three pairs of neighbours at x. Since each nonedge multiplicity is even, three times t(x) is even. Our edge bound gives

    4 d(x) <= 3 t(x)        d(x) >= 3

At t equal to four, d must equal three. The copies then share the full star at x. The proper closure lemma of Study 640 shows that distinct copies sharing the star cannot also share a nonneighbour of x. Each of the six remote points in a copy must occur again, a contradiction. Thus t is at least six.

## 5   Counting and scope

Write s for the number of vertices of Y0. Study 443 gives p plus T equal to 1540. Under exact balance the vertices meeting deviations of e from 1540 are precisely those of Y0, since each copy vertex has nonneighbours within that copy. Study 639 gives at least 57.

    10P = sum t(x) >= 6s >= 342       P >= 35

With nonzero Z the local parity argument no longer applies, but the bound 32 of Study 640 does. Thus balance alone yields at least 32 across both branches. Balance has not been removed here.

## 6   Checks and controls

The program exhausts the six omission permutations and constructs every rectangle at each edge of the degree-three and degree-seven Moore graphs. The former has one per edge, the latter 45 with row multiplicity 15. Neither satisfies the local parity premise. They test the bijection and the need to distinguish hypotheses.

Lean proves restrictions on omissions, the triangle contradiction from three diagonal pairs and multiplicity budgets. The rectangle bijection and use of the closure lemma are written arguments.

## A   All column identifications

Cells are numbered 3i+j. Omission permutation, forced triangle and all diagonal edges.

    perm    tri    edges
    012     048    04 08 13 26 48 57
    021     057    05 07 16 23 48 57
    102     138    04 13 18 27 38 56
    120     156    07 15 16 24 38 56
    201     237    05 18 23 27 37 46
    210     246    08 15 24 26 37 46

## B   Edge audit    d = 3

Rectangle count and usage of each row and column.

      u   v    m    rows                columns
      0   7    1    1 1                 1 1
      0   8    1    1 1                 1 1
      0   9    1    1 1                 1 1
      1   5    1    1 1                 1 1
      1   6    1    1 1                 1 1
      1   9    1    1 1                 1 1
      2   4    1    1 1                 1 1
      2   6    1    1 1                 1 1
      2   8    1    1 1                 1 1
      3   4    1    1 1                 1 1
      3   5    1    1 1                 1 1
      3   7    1    1 1                 1 1
      4   9    1    1 1                 1 1
      5   8    1    1 1                 1 1
      6   7    1    1 1                 1 1

## B   Edge audit    d = 7

Rectangle count and usage of each row and column.

      u   v    m    rows                columns
      0   1   45    15 15 15 15 15 15   15 15 15 15 15 15
      0   4   45    15 15 15 15 15 15   15 15 15 15 15 15
      0  25   45    15 15 15 15 15 15   15 15 15 15 15 15
      0  30   45    15 15 15 15 15 15   15 15 15 15 15 15
      0  35   45    15 15 15 15 15 15   15 15 15 15 15 15
      0  40   45    15 15 15 15 15 15   15 15 15 15 15 15
      0  45   45    15 15 15 15 15 15   15 15 15 15 15 15
      1   2   45    15 15 15 15 15 15   15 15 15 15 15 15
      1  26   45    15 15 15 15 15 15   15 15 15 15 15 15
      1  31   45    15 15 15 15 15 15   15 15 15 15 15 15
      1  36   45    15 15 15 15 15 15   15 15 15 15 15 15
      1  41   45    15 15 15 15 15 15   15 15 15 15 15 15
      1  46   45    15 15 15 15 15 15   15 15 15 15 15 15
      2   3   45    15 15 15 15 15 15   15 15 15 15 15 15
      2  27   45    15 15 15 15 15 15   15 15 15 15 15 15
      2  32   45    15 15 15 15 15 15   15 15 15 15 15 15
      2  37   45    15 15 15 15 15 15   15 15 15 15 15 15
      2  42   45    15 15 15 15 15 15   15 15 15 15 15 15
      2  47   45    15 15 15 15 15 15   15 15 15 15 15 15
      3   4   45    15 15 15 15 15 15   15 15 15 15 15 15
      3  28   45    15 15 15 15 15 15   15 15 15 15 15 15
      3  33   45    15 15 15 15 15 15   15 15 15 15 15 15
      3  38   45    15 15 15 15 15 15   15 15 15 15 15 15
      3  43   45    15 15 15 15 15 15   15 15 15 15 15 15
      3  48   45    15 15 15 15 15 15   15 15 15 15 15 15
      4  29   45    15 15 15 15 15 15   15 15 15 15 15 15
      4  34   45    15 15 15 15 15 15   15 15 15 15 15 15
      4  39   45    15 15 15 15 15 15   15 15 15 15 15 15
      4  44   45    15 15 15 15 15 15   15 15 15 15 15 15
      4  49   45    15 15 15 15 15 15   15 15 15 15 15 15
      5   6   45    15 15 15 15 15 15   15 15 15 15 15 15
      5   9   45    15 15 15 15 15 15   15 15 15 15 15 15
      5  25   45    15 15 15 15 15 15   15 15 15 15 15 15
      5  31   45    15 15 15 15 15 15   15 15 15 15 15 15
      5  37   45    15 15 15 15 15 15   15 15 15 15 15 15
      5  43   45    15 15 15 15 15 15   15 15 15 15 15 15
      5  49   45    15 15 15 15 15 15   15 15 15 15 15 15
      6   7   45    15 15 15 15 15 15   15 15 15 15 15 15
      6  26   45    15 15 15 15 15 15   15 15 15 15 15 15
      6  32   45    15 15 15 15 15 15   15 15 15 15 15 15
      6  38   45    15 15 15 15 15 15   15 15 15 15 15 15
      6  44   45    15 15 15 15 15 15   15 15 15 15 15 15
      6  45   45    15 15 15 15 15 15   15 15 15 15 15 15
      7   8   45    15 15 15 15 15 15   15 15 15 15 15 15
      7  27   45    15 15 15 15 15 15   15 15 15 15 15 15
      7  33   45    15 15 15 15 15 15   15 15 15 15 15 15
      7  39   45    15 15 15 15 15 15   15 15 15 15 15 15
      7  40   45    15 15 15 15 15 15   15 15 15 15 15 15
      7  46   45    15 15 15 15 15 15   15 15 15 15 15 15
      8   9   45    15 15 15 15 15 15   15 15 15 15 15 15
      8  28   45    15 15 15 15 15 15   15 15 15 15 15 15
      8  34   45    15 15 15 15 15 15   15 15 15 15 15 15
      8  35   45    15 15 15 15 15 15   15 15 15 15 15 15
      8  41   45    15 15 15 15 15 15   15 15 15 15 15 15
      8  47   45    15 15 15 15 15 15   15 15 15 15 15 15
      9  29   45    15 15 15 15 15 15   15 15 15 15 15 15
      9  30   45    15 15 15 15 15 15   15 15 15 15 15 15
      9  36   45    15 15 15 15 15 15   15 15 15 15 15 15
      9  42   45    15 15 15 15 15 15   15 15 15 15 15 15
      9  48   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  11   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  14   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  25   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  32   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  39   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  41   45    15 15 15 15 15 15   15 15 15 15 15 15
     10  48   45    15 15 15 15 15 15   15 15 15 15 15 15
     11  12   45    15 15 15 15 15 15   15 15 15 15 15 15
     11  26   45    15 15 15 15 15 15   15 15 15 15 15 15
     11  33   45    15 15 15 15 15 15   15 15 15 15 15 15
     11  35   45    15 15 15 15 15 15   15 15 15 15 15 15
     11  42   45    15 15 15 15 15 15   15 15 15 15 15 15
     11  49   45    15 15 15 15 15 15   15 15 15 15 15 15
     12  13   45    15 15 15 15 15 15   15 15 15 15 15 15
     12  27   45    15 15 15 15 15 15   15 15 15 15 15 15
     12  34   45    15 15 15 15 15 15   15 15 15 15 15 15
     12  36   45    15 15 15 15 15 15   15 15 15 15 15 15
     12  43   45    15 15 15 15 15 15   15 15 15 15 15 15
     12  45   45    15 15 15 15 15 15   15 15 15 15 15 15
     13  14   45    15 15 15 15 15 15   15 15 15 15 15 15
     13  28   45    15 15 15 15 15 15   15 15 15 15 15 15
     13  30   45    15 15 15 15 15 15   15 15 15 15 15 15
     13  37   45    15 15 15 15 15 15   15 15 15 15 15 15
     13  44   45    15 15 15 15 15 15   15 15 15 15 15 15
     13  46   45    15 15 15 15 15 15   15 15 15 15 15 15
     14  29   45    15 15 15 15 15 15   15 15 15 15 15 15
     14  31   45    15 15 15 15 15 15   15 15 15 15 15 15
     14  38   45    15 15 15 15 15 15   15 15 15 15 15 15
     14  40   45    15 15 15 15 15 15   15 15 15 15 15 15
     14  47   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  16   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  19   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  25   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  33   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  36   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  44   45    15 15 15 15 15 15   15 15 15 15 15 15
     15  47   45    15 15 15 15 15 15   15 15 15 15 15 15
     16  17   45    15 15 15 15 15 15   15 15 15 15 15 15
     16  26   45    15 15 15 15 15 15   15 15 15 15 15 15
     16  34   45    15 15 15 15 15 15   15 15 15 15 15 15
     16  37   45    15 15 15 15 15 15   15 15 15 15 15 15
     16  40   45    15 15 15 15 15 15   15 15 15 15 15 15
     16  48   45    15 15 15 15 15 15   15 15 15 15 15 15
     17  18   45    15 15 15 15 15 15   15 15 15 15 15 15
     17  27   45    15 15 15 15 15 15   15 15 15 15 15 15
     17  30   45    15 15 15 15 15 15   15 15 15 15 15 15
     17  38   45    15 15 15 15 15 15   15 15 15 15 15 15
     17  41   45    15 15 15 15 15 15   15 15 15 15 15 15
     17  49   45    15 15 15 15 15 15   15 15 15 15 15 15
     18  19   45    15 15 15 15 15 15   15 15 15 15 15 15
     18  28   45    15 15 15 15 15 15   15 15 15 15 15 15
     18  31   45    15 15 15 15 15 15   15 15 15 15 15 15
     18  39   45    15 15 15 15 15 15   15 15 15 15 15 15
     18  42   45    15 15 15 15 15 15   15 15 15 15 15 15
     18  45   45    15 15 15 15 15 15   15 15 15 15 15 15
     19  29   45    15 15 15 15 15 15   15 15 15 15 15 15
     19  32   45    15 15 15 15 15 15   15 15 15 15 15 15
     19  35   45    15 15 15 15 15 15   15 15 15 15 15 15
     19  43   45    15 15 15 15 15 15   15 15 15 15 15 15
     19  46   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  21   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  24   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  25   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  34   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  38   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  42   45    15 15 15 15 15 15   15 15 15 15 15 15
     20  46   45    15 15 15 15 15 15   15 15 15 15 15 15
     21  22   45    15 15 15 15 15 15   15 15 15 15 15 15
     21  26   45    15 15 15 15 15 15   15 15 15 15 15 15
     21  30   45    15 15 15 15 15 15   15 15 15 15 15 15
     21  39   45    15 15 15 15 15 15   15 15 15 15 15 15
     21  43   45    15 15 15 15 15 15   15 15 15 15 15 15
     21  47   45    15 15 15 15 15 15   15 15 15 15 15 15
     22  23   45    15 15 15 15 15 15   15 15 15 15 15 15
     22  27   45    15 15 15 15 15 15   15 15 15 15 15 15
     22  31   45    15 15 15 15 15 15   15 15 15 15 15 15
     22  35   45    15 15 15 15 15 15   15 15 15 15 15 15
     22  44   45    15 15 15 15 15 15   15 15 15 15 15 15
     22  48   45    15 15 15 15 15 15   15 15 15 15 15 15
     23  24   45    15 15 15 15 15 15   15 15 15 15 15 15
     23  28   45    15 15 15 15 15 15   15 15 15 15 15 15
     23  32   45    15 15 15 15 15 15   15 15 15 15 15 15
     23  36   45    15 15 15 15 15 15   15 15 15 15 15 15
     23  40   45    15 15 15 15 15 15   15 15 15 15 15 15
     23  49   45    15 15 15 15 15 15   15 15 15 15 15 15
     24  29   45    15 15 15 15 15 15   15 15 15 15 15 15
     24  33   45    15 15 15 15 15 15   15 15 15 15 15 15
     24  37   45    15 15 15 15 15 15   15 15 15 15 15 15
     24  41   45    15 15 15 15 15 15   15 15 15 15 15 15
     24  45   45    15 15 15 15 15 15   15 15 15 15 15 15
     25  27   45    15 15 15 15 15 15   15 15 15 15 15 15
     25  28   45    15 15 15 15 15 15   15 15 15 15 15 15
     26  28   45    15 15 15 15 15 15   15 15 15 15 15 15
     26  29   45    15 15 15 15 15 15   15 15 15 15 15 15
     27  29   45    15 15 15 15 15 15   15 15 15 15 15 15
     30  32   45    15 15 15 15 15 15   15 15 15 15 15 15
     30  33   45    15 15 15 15 15 15   15 15 15 15 15 15
     31  33   45    15 15 15 15 15 15   15 15 15 15 15 15
     31  34   45    15 15 15 15 15 15   15 15 15 15 15 15
     32  34   45    15 15 15 15 15 15   15 15 15 15 15 15
     35  37   45    15 15 15 15 15 15   15 15 15 15 15 15
     35  38   45    15 15 15 15 15 15   15 15 15 15 15 15
     36  38   45    15 15 15 15 15 15   15 15 15 15 15 15
     36  39   45    15 15 15 15 15 15   15 15 15 15 15 15
     37  39   45    15 15 15 15 15 15   15 15 15 15 15 15
     40  42   45    15 15 15 15 15 15   15 15 15 15 15 15
     40  43   45    15 15 15 15 15 15   15 15 15 15 15 15
     41  43   45    15 15 15 15 15 15   15 15 15 15 15 15
     41  44   45    15 15 15 15 15 15   15 15 15 15 15 15
     42  44   45    15 15 15 15 15 15   15 15 15 15 15 15
     45  47   45    15 15 15 15 15 15   15 15 15 15 15 15
     45  48   45    15 15 15 15 15 15   15 15 15 15 15 15
     46  48   45    15 15 15 15 15 15   15 15 15 15 15 15
     46  49   45    15 15 15 15 15 15   15 15 15 15 15 15
     47  49   45    15 15 15 15 15 15   15 15 15 15 15 15

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P641.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S641
    def side (a b c : Nat) := ((a+b+c)%2=0  /\  a<=1  /\  b<=1  /\  c<=1)
    def ok (n : Nat) := decide (n=0  \/  n=2)
    theorem frequency (k : Nat) (h : k<=3) (p : k%2=0) (pos : 0<k) : k=2 := by 
        omega
    theorem duplicate (a b : Nat) (h : a<=2) (k : b<=2)
        (m : a%2=0  /\  b%2=0) (u : a>0  /\  b>0) : a=b := by omega
    theorem triple (r : Nat) (h : 2*r=3*2) : r=3 := by omega
    theorem missing (a b c : Nat) (ab : a+b=2) (bc : b+c=2) (ac : a+c=2) :
        a=1  /\  b=1  /\  c=1 := by omega
    def free (E : Nat  ->  Nat  ->  Prop) := forall  a b c, E a b  ->  E b c  ->  E
         c a  ->  False
    def diagonal (E : Nat  ->  Nat  ->  Prop) (w : Nat  ->  Nat  ->  Nat) (i j : 
        Nat) :=
      E (w i i) (w j j)  /\  E (w i j) (w j i)
    theorem forbidden (E : Nat  ->  Nat  ->  Prop) (w : Nat  ->  Nat  ->  Nat) (h :
         free E)
        (a : diagonal E w 0 1) (b : diagonal E w 1 2) (c : diagonal E w 2 0) : 
        False :=
      h _ _ _ a.1 b.1 c.1
    theorem total (m d : Nat) (a : 4*d<=3*m) (b : 3<=d) (c : m%2=0)
        (v : m=4  ->  d>=4) : 6<=m := by omega
    theorem fourStar (m : Nat) (p : 6<=m) (h : m<=4) : False := by omega
    theorem incidence (m s p : Nat) (x : m>=6*s) (y : m=10*p) (u : s>=57) : 35<=p 
        := by omega
    #print axioms frequency
    #print axioms duplicate
    #print axioms triple
    #print axioms missing
    #print axioms forbidden
    #print axioms total
    #print axioms fourStar
    #print axioms incidence
    end S641

