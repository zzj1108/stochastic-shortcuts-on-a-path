# Short support classification and degree floors after successive deletions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

We give a binary sparsity test valid after arbitrary vertex deletions. On short remaining support the graph must be complete bipartite or complete tripartite. On longer support accounting for every neighbor of a minimum degree vertex can improve the maximum degree bound from a single edge.

## 1   Rows removed along with vertices

Let H be the odd-table graph with AHA zero by Study 639. Delete any set W of w vertices and omit isolates from the remaining induced graph J. Keep the rows of host adjacency A having no neighbor in W and restrict columns to active vertices of J. Call the result T.

    T J T^t = 0       g=58-w

Deleted columns vanish on retained rows. Each surviving column intersects each deleted column in at most one row, so its weight is at least g minus one. Study 661 gives kernel distance at least g and its product bound for every remaining edge. The degrees need no longer be even.

## 2   Complete shape on short support

Suppose J is nonempty with s active points, t edges and maximum degree L. Write q for the nullity of T. Its transpose image has codimension q and J maps this image into the kernel. Thus J has rank at most twice q. For two independent kernel words the weights of both and their sum count each coordinate zero or twice.

    s >= g        2s < 3g  implies  q=1

In the short range a nonzero edge gives an invertible principal pair and J has rank two. Use the two rows of this edge as a basis. Every vertex reads a nonzero two-bit label in these rows, or its column would vanish. The adjacency of two vertices equals the determinant of their labels because the two basis rows interchange unit coordinates on the chosen columns.

Thus distinct classes are completely joined and each class is independent. For smallest nonempty size a, L equals s minus a and aL edges cross that class. With two or three classes we obtain

    2L >= g        t >= L(g-L)

## 3   A lightest neighbor on long support

If twice s is at least three times g, take a minimum positive degree vertex of degree d and let l be the smallest degree of its neighbors. At least d vertices have degree at least l and all others have degree at least d. Combine the total degree constraint with the product bound on this edge.

    d <= l <= L       d(ceil(3g/2)-d+l) <= 2t
    (g-d)_+ (g-l)_+ + l <= 2t

For example with g equal to 58 and t at most 720, short support forces L at least 40 and long support at least 26. Taking the smaller gives a guaranteed edge loss in a deletion step.

## 4   Checks

Lean checks two-word accounting, nonempty class degree arithmetic and the long support inequality. The program enumerates class sizes and candidates in both ranges. Row restriction, rank and label arguments are in the text.

## Degree floors in both support ranges

Use multipartite graphs for short support and scan minimum degree with its lightest neighbor otherwise.

      g     b   short    long     d   floor
     39   200      33      29     2      29
     39   400      20      11    11      11
     39   600      20       5     4       5
     39   720      20       2     1       2
     42   200      37      33     2      33
     42   400      28      17    11      17
     42   600      21       8     7       8
     42   720      21       5     4       5
     45   200      40      37     1      37
     45   400      33      24     9      24
     45   600      23      11    11      11
     45   720      23       8     7       8
     50   200      46      43     1      43
     50   400      40      32     8      32
     50   600      30      16    16      16
     50   720      25      13    12      13
     55   200      52      49     1      49
     55   400      47      40     5      40
     55   600      40      28    12      28
     55   720      34      18    17      18
     58   200      55      52     1      52
     58   400      50      44     4      44
     58   600      45      34    10      34
     58   720      40      26    14      26

## Finite check of three label classes

All three classes in the table are nonempty. The two-class case is checked separately.

       s   triples    min sum    min cost
       3        1          2           3
       4        1          3           5
       5        2          4           7
       6        3          4           9
       7        4          5          11
       8        5          6          13
       9        7          6          15
      10        8          7          17
      11       10          8          19
      12       12          8          21
      13       14          9          23
      14       16         10          25
      15       19         10          27
      16       21         11          29
      17       24         12          31
      18       27         12          33
      19       30         13          35

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P675.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S675
    theorem support (g a b c s : Nat)
        (first : g <= a) (second : g <= b) (sum : g <= c)
        (slots : a+b+c <= 2*s) : 3*g <= 2*s := by omega
    theorem short (g a b c l t : Nat) (sm : a <= b) (ord : b <= c)
        (dist : g <= a+b+c) (deg : l=b+c)
        (size : t=a*b+a*c+b*c) :
        g <= 2*l  /\  l*(g-l) <= t := by
      have u := Nat.mul_le_mul_right l (show g-l <= a by omega)
      have e : a*l = a*b+a*c := by rw [deg,Nat.mul_add]
      rw [e] at u
      rw [Nat.mul_comm l]
      omega
    theorem large (s g d l total : Nat) (hs : 3*g <= 2*s)
        (u : d <= s) (a : d*(s-d) + d*l <= total) :
        d*((3*g+1)/2-d+l) <= total := by
      have f := Nat.mul_le_mul_left d (show (3*g+1)/2-d <= s-d by omega)
      rw [Nat.mul_add]
      omega
    theorem neighborCost (g d l cap : Nat)
        (b : (g-d)*(g-l)+l <= 2*cap) (a : l <= g) :
        (g-d-1)*(g-l) <= 2*cap-g := by
      rw [Nat.sub_mul,Nat.one_mul]
      omega
    theorem capStep (t u v loss : Nat) (a : u <= t)
        (b : loss <= v) (j : v <= u) :
        u-v <= t-loss := by omega
    #print axioms support
    #print axioms short
    #print axioms large
    #print axioms neighborCost
    #print axioms capStep
    end S675

