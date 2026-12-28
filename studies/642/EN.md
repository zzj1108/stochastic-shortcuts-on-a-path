# Pentagon pairings and complete graph covers at a vertex of degree four

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Suppose every nonedge has even Petersen multiplicity. At any vertex of degree four in the union of the copies, the copies through the vertex form a triangle-free cover of the complete graph on four points. All four incident edges have the same multiplicity. We deduce a uniform eightfold incidence bound.

## 1   The union and its stars

In a hypothetical simple graph of parameters (3250,57,0,1), let Y contain the vertices and edges used by induced Petersen copies. Fix x in Y. Each copy through x selects three neighbors, called directions. It has two vertices at distance two below each direction, called leaves. Different directions have disjoint leaves by absence of squares.

The intersection of two copies contains the unique center of each nonadjacent pair in it. The closed-set classification in Study 640 bounds a proper intersection by five. Copies sharing the center and all three directions cannot share a leaf. Its matched leaf in another direction would give six common points. Since leaves have to repeat, the minimum degree of Y is at least four.

## 2   Every leaf repeats exactly once

Assume x has just four directions. Color a copy by the direction it omits. For a fixed leaf and its direction there are three possible colors, with no repetition within a color. Its number of occurrences at x is the positive even multiplicity of its nonedge with x. Thus it occurs exactly twice.

Two different colors share two directions i,j. If the copies also share an i-leaf, its center with j is a shared j-leaf. These five common points form a pentagon. The intersection bound now excludes every additional common leaf.

## 3   A local bijection

Use the copies at x as vertices and the shared pentagons above as edges. For a fixed copy let a,b,c count its neighbors of the three other colors. The two leaves in each direction lead to different partners. Only two other colors retain that direction. Hence

    a + b = b + c = c + a = 2

The solution consists of three ones. Each color pair carries a perfect matching and the four fibers have equal size k. Each direction is chosen by three colors. Since leaves occur twice, exactly 3k distinct leaves appear under each direction.

## 4   Why the cover has no triangle

A triangle would use three different colors retaining one common direction u. In the rectangle description at the host edge xu, the row pairs are the three two-subsets of the other directions. The column pairs meet pairwise, with no label appearing three times. They too are all two-subsets of three labels.

Index the two sides by the rectangle omitting each label. The equal-index cells yield the triangle of Study 641. Only the three selected rectangles enter this contradiction, irrespective of any additional rectangles. The cover is triangle-free.

## 5   From coverings to bounds

Write t for the number of copies at x and m for an incident edge multiplicity. At degree four, t equals 4k and m equals 3k. Study 641 gives m at least four, so k is at least two. Each neighbor has 3k distinct leaf neighbors in Y. A degree-four vertex therefore meets only vertices of degree at least seven.

At degree d at least five, t is even with three times t at least four times d. Again t is at least eight. Let P count copies and s count vertices of Y. By Study 639, if the separated transposition total equals the even permutation count on each nonedge, the all-even branch satisfies

    10P >= 8s >= 456        P >= 46

## 6   Finite tests and limits

Label along a spanning star of the base graph to make its three matches identities. Exhaustion of the other three permutations leaves one of eight assignments at two sheets and six at three sheets. These are candidate covers. Additional edges between leaves still require examination.

Lean checks leaf multiplicities, partner equations, matching sizes, incidence bounds and the contradiction given three cell edges. Closure, the construction of the cover and the origin of those edges are proved in the text.

## Triangles in normalized covers

Tree matches are fixed. Remaining sheets stay labelled.

     k    t    m   triads     covers   admissible
     1    4    3       4          1      False
     2    8    6       0          1       True
     2    8    6       4          6      False
     2    8    6       8          1      False
     3   12    9       0          6       True
     3   12    9       2         72      False
     3   12    9       3          8      False
     3   12    9       4         27      False
     3   12    9       5         72      False
     3   12    9       6         12      False
     3   12    9       8         18      False
     3   12    9      12          1      False
     4   16   12       0        321       True
     4   16   12       1        864      False
     4   16   12       2       2256      False
     4   16   12       3       2112      False
     4   16   12       4       3684      False
     4   16   12       5       1152      False
     4   16   12       6       2112      False
     4   16   12       7        704      False
     4   16   12       8        246      False
     4   16   12       9        288      False
     4   16   12      10         48      False
     4   16   12      12         36      False
     4   16   12      16          1      False

## Degree thresholds

Last column assumes this minimum degree throughout and s at least 57.

      d     4d   min t   slack   lower(P)
      4     16       8       8         46
      5     20       8       4         46
      6     24       8       0         46
      7     28      10       2         57
      8     32      12       4         69
      9     36      12       0         69
     10     40      14       2         80
     11     44      16       4         92
     12     48      16       0         92
     13     52      18       2        103
     14     56      20       4        114
     15     60      20       0        114
     16     64      22       2        126
     17     68      24       4        137
     18     72      24       0        137
     19     76      26       2        149
     20     80      28       4        160
     21     84      28       0        160

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P642.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S642
    theorem leaf (n : Nat) (h : n <= 3) (hp : n > 0)
        (he : n % 2 = 0) : n = 2 := by omega
     
    theorem partners (a b c : Nat) (h : a + b = 2)
        (j : a + c = 2) (k : b + c = 2) : a = 1  /\  b = 1  /\  c = 1 := by
      omega
     
    theorem matchSizes (a b c d ab bc cd : Nat)
        (h : a = ab  /\  b = ab) (i : b = bc  /\  c = bc)
        (j : c = cd  /\  d = cd) : a = b  /\  b = c  /\  c = d := by omega
     
    theorem structureAtFour (k t m leaves : Nat)
        (e : t = k + k + k + k) (f : m + k = t)
        (g : 2 * leaves = 2 * m) (h : 4 <= m) :
        2 <= k  /\  8 <= t  /\  6 <= m  /\  leaves = 3 * k := by omega
     
    theorem incidence (d t : Nat) (minD : 4 <= d)
        (budget : 4 * d <= 3 * t) (even : t % 2 = 0)
        (low : d = 4  ->  exists  k : Nat, t = 4 * k) :
        8 <= t := by
      by_cases h : d = 4
      * obtain <k, hk> := low h
        omega
      * omega
     
    theorem global (s p : Nat) (hs : 57 <= s) (sum : 8 * s <= 10 * p) :
        46 <= p := by omega
     
    theorem noTriangle {V : Type} (E : V  ->  V  ->  Prop)
        (girth : forall  i j k, E i j  ->  E j k  ->  E k i  ->  False)
        (v : Fin 3  ->  V) (a : E (v 0) (v 1)) (b : E (v 1) (v 2))
        (c : E (v 2) (v 0)) : False := girth _ _ _ a b c
    #print axioms leaf
    #print axioms partners
    #print axioms matchSizes
    #print axioms structureAtFour
    #print axioms incidence
    #print axioms global
    #print axioms noTriangle
    end S642

