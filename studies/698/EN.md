# An exact sharing bound inside a Petersen copy

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Study 650 used the number of surviving remote points in each copy to obtain a load bound of 36. By placing all charged vertices in the same induced subgraph and using individual internal degrees, the bound falls to 30. It is exact for the local pricing rule.

## 1   Who is charged

Let H be the odd-table graph, U its active set and E the endpoints of odd corrections. Let t(x) count Petersen copies containing x. Let W unite H neighbourhoods of vertices in U outside E with t at most three. Charge only vertices of U outside both E and W.

Each charged vertex belongs to a copy since its H column equals copy parity and is nonzero. Split twelve units equally among its copies. In a fixed copy write S for the charged set, k for its size and j for the degree of x within S.

## 2   Simultaneous constraints

If t is at most three, every other nonadjacent point in S avoids W. Its copy multiplicity with x is even and it must occur again. By Study 679 each further copy covers at most two such points. For t at least four the same inequality follows from the six remote points available.

    k-1-j <= 2(t-1)      t >= 1+ceil((k-1-j)/2)

For zero, one to two, three to four, or five to six remote points, the respective load caps are 12, 6, 4 and 3. It remains to examine degrees inside S in the cubic graph of girth five.

## 3   Four critical sizes

For k three or four at most one vertex is adjacent to all others, or two such vertices and a third form a triangle. Load is at most twelve plus six per remaining vertex. For k six at most three vertices have internal degree three. Otherwise there are at least four, yet the six-set spans at most six edges since its four-point complement spans at most three and their degree sums differ by six.

Four vertices of degree three would exhaust twelve degrees and induce a clique. Thus the load is at most three times six plus three times four. For k eight the two complementary points send out at least four edges. At least two charged vertices have internal degree below three, giving at most six times four plus twice three.

All other sizes follow from the individual caps. With all ten points each cap is three, so this rule alone cannot beat 30. A family of actual copies need not attain equality.

## 4   Total cost and verification

Write u, z and w for the sizes of U, E and W. Adding the local bounds gives

    12u <= 30P + 12z + 12w

Lean derives prices and the load bound from degree conditions. The program generates the Petersen graph on pairs of a five-set and independently checks all 1024 charged subsets.

## Maxima by charged size

All 1024 subsets of the Petersen graph are checked.

       k    sets  profiles      max     ties
       0       1         1        0        1
       1      10         1       12       10
       2      45         2       24       15
       3     120         3       24       30
       4     210         6       30       10
       5     252         6       30       12
       6     210         6       28       15
       7     120         4       28       30
       8      45         2       28       15
       9      10         1       27       10
      10       1         1       30        1

## Induced degree profiles

Columns n0 through n3 count the four possible internal degrees.

      k   n0   n1   n2   n3   cost   count
      0    0    0    0    0      0       1
      1    1    0    0    0     12      10
      2    0    2    0    0     24      15
      2    2    0    0    0     12      30
      3    0    2    1    0     24      30
      3    1    2    0    0     18      60
      3    3    0    0    0     18      30
      4    0    2    2    0     24      60
      4    0    3    0    1     30      10
      4    0    4    0    0     24      15
      4    1    2    1    0     22      60
      4    2    2    0    0     20      60
      4    4    0    0    0     16       5
      5    0    0    5    0     30      12
      5    0    2    3    0     26      60
      5    0    3    1    1     24      60
      5    1    2    2    0     24      60
      5    1    4    0    0     20      30
      5    2    2    1    0     22      30
      6    0    0    6    0     24      10
      6    0    1    4    1     26      60
      6    0    3    2    1     26      60
      6    0    4    0    2     28      15
      6    0    6    0    0     24       5
      6    1    2    3    0     23      60
      7    0    0    5    2     28      30
      7    0    2    3    2     26      60
      7    0    3    3    1     25      20
      7    1    0    6    0     27      10
      8    0    0    4    4     28      15
      8    0    1    4    3     27      30
      9    0    0    3    6     27      10
     10    0    0    0   10     30       1

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P698.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S698
    def charge (k j : Nat) := if k <= j+1 then 12 else if k <= j+3 then 6
                              else if k <= j+5 then 4 else 3
    theorem price (k j t : Nat) (pos : 0 < t) (h : k+1 <= j+2*t) :
        12 <= (charge k j)*t := by
      unfold charge
      split
      * omega
      * split
        * omega
        * split <;> omega
    def loadAt (k a b c d : Nat) :=
      charge k 0*a + charge k 1*b + charge k 2*c + charge k 3*d
    theorem localCost (k a b c d : Nat)
        (cnt : a+b+c+d=k) (size : k <= 10)
        (three : k=3  ->  c+d <= 1)
        (four : k=4  ->  d <= 1)
        (six : k=6  ->  d <= 3)
        (eight : k=8  ->  d <= 6) :
        loadAt k a b c d <= 30 := by
      have v : k=0  \/  k=1  \/  k=2  \/  k=3  \/  k=4  \/  k=5  \/  k=6  \/  k=7  
        \/  k=8  \/  k=9  \/  k=10 := by omega
      rcases v with v|v|v|v|v|v|v|v|v|v|v <;> subst v <;>
        simp [loadAt,charge] at * <;> omega
    theorem volume (u w z P : Nat) (cap : 12*u <= 30*P+12*w+12*z)
        (margin : 290+w <= u) : 116 <= P+z := by omega
    #print axioms price
    #print axioms localCost
    #print axioms volume
    end S698

