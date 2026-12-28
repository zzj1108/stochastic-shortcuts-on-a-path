# The direction matrix of odd corrections and classification through six tables

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Define the correction as the separated transposition total minus the even permutation count. Without assuming evenness, we show that up to 28 odd corrections yield an even-degree direction subgraph in the host. We derive an exact binary matrix error term and classify the direction patterns through six odd tables of correction.

## 1   From tables to directions

In a hypothetical degree-57 Moore graph of diameter two write A for adjacency, H for even permutation counts modulo two and Z for Petersen multiplicities modulo two. Let R be the graph of odd corrections with m edges. Study 443 gives R equal to H plus Z since 1540 is even. By Study 651 both row weights and the edge count of H are even. Each copy gives six remote points and thirty nonedges in Z, so R has both properties.

Put each R edge xy in the neighborhood of its unique center o, obtaining the angle graph at each center. Define D(ox) to be the degree of x there modulo two, and zero off host edges. Each row sums to zero. Each R edge contributes at most two directed positions.

    D(ox) = (AR)(ox) = (AH)(ox)       for x adjacent to o

The last equality holds since a copy contributes a triangle or nothing within the neighborhood of a center.

## 2   A small cut forces symmetry

Study 652 identifies the sum of D and its transpose as a host cut. If m is at most 28, the cut has at most 56 edges. Every nontrivial cut has at least 57. Count directly for a smaller side of one or two vertices. From three on the spectral estimate of Study 652 gives at least 75. Hence D is symmetric.

Now D represents an undirected graph with h at most m edges and even degrees. A nonempty such graph contains a cycle, so h is at least five.

## 3   Recovering the exact error

Use C,B,d,L from Study 639. C is the concurrent term, B the unswitched edge matrix, d its row sums and L the switch by d. Let F be I plus A, J the all-ones matrix and Dg the diagonal matrix of d. The established identities are

    H = C+AL+LA        L = B+Dg A+A Dg
    C+AC+CA = F B F + JB + BJ        AF = FA = J

Expand H plus AH plus HA. The extra L terms are JL plus LJ since A squared equals A plus J. On the other hand F(L+B)F equals F Dg J plus J Dg F. The row sums of L are Ad, so this is exactly JB plus BJ plus JL plus LJ.

On an edge ox, AH equals L(ox) plus the row sum of L at o. Indeed AC vanishes on edges. The square of A times L gives AL plus JL, with AL zero on edges. In ALA the incident edges at the two ends are counted with the common edge counted just once and no other terms by girth. Combining gives the stated row sum.

When D is symmetric the row sums of L agree along edges and hence globally. Thus D differs from L by zero or A and FAF vanishes. This gives

    H + AH + HA = F D F

## 4   Four and six

For m through four the direction graph is empty. Each nonempty angle graph then has even degrees and at least three edges. Since m is even and R is simple and even-degree, a nonempty case consists of four edges forming a quadrangle at one center. This quadrangle lies in the nonedge graph.

With six edges and empty D there is one six-edge even-degree angle graph or two triangles at distinct centers. For nonempty D there is just a pentagon or a hexagon, since a second edge-disjoint cycle needs five further edges.

For a hexagon each cycle vertex supplies a single angle between its predecessor and successor. A pentagon has one extra angle. An off-cycle center cannot keep even degrees with just one angle. Thus one center replaces a direct angle by a two-edge angle path through a third neighbor.

## 5   Verification

Lean checks small cuts, direction budgets, the case split and zero-error elimination. The program enumerates three through six edges on six angle labels and checks the direct angles of both cycle sizes. Matrix derivations and geometric interpretation are in the text.

## Local angle graphs on six directions

Edge count followed by directed mask weight. Labels retained.

      m  odd                 degrees   count
      3    0              (2, 2, 2)      20
      3    2           (1, 1, 2, 2)     180
      3    4        (1, 1, 1, 1, 2)     180
      3    4           (1, 1, 1, 3)      60
      3    6     (1, 1, 1, 1, 1, 1)      15
      4    0           (2, 2, 2, 2)      45
      4    2        (1, 1, 2, 2, 2)     420
      4    2           (1, 2, 2, 3)     180
      4    4     (1, 1, 1, 1, 2, 2)     270
      4    4        (1, 1, 1, 1, 4)      30
      4    4        (1, 1, 1, 2, 3)     360
      4    6     (1, 1, 1, 1, 1, 3)      60
      5    0        (2, 2, 2, 2, 2)      72
      5    2     (1, 1, 2, 2, 2, 2)     465
      5    2        (1, 1, 2, 2, 4)     180
      5    2        (1, 2, 2, 2, 3)     720
      5    2           (2, 2, 3, 3)      90
      5    4     (1, 1, 1, 1, 2, 4)     120
      5    4     (1, 1, 1, 2, 2, 3)     900
      5    4        (1, 1, 2, 3, 3)     360
      5    6     (1, 1, 1, 1, 1, 5)       6
      5    6     (1, 1, 1, 1, 3, 3)      90
      6    0     (2, 2, 2, 2, 2, 2)      70
      6    0        (2, 2, 2, 2, 4)      90
      6    2     (1, 1, 2, 2, 2, 4)     540
      6    2     (1, 2, 2, 2, 2, 3)    1080
      6    2        (1, 2, 2, 3, 4)     360
      6    2        (2, 2, 2, 3, 3)     420
      6    4     (1, 1, 1, 2, 2, 5)      60
      6    4     (1, 1, 1, 2, 3, 4)     360
      6    4     (1, 1, 2, 2, 3, 3)    1530
      6    4        (1, 2, 3, 3, 3)     360
      6    4           (3, 3, 3, 3)      15
      6    6     (1, 1, 1, 3, 3, 3)     120

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P655.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S655
    theorem cutSmall (n m t : Nat) (a : 25*n <= t)
        (b : t <= 2*m) (c : m <= 28)
        (one : n = 1  ->  57 <= t) (two : n = 2  ->  112 <= t) :
        n = 0 := by omega
     
    theorem edgeMask (c d f : Bool) :
        (c ^^ d ^^ f ^^ f) = (c ^^ d) := by
      cases c <;> cases d <;> cases f <;> decide
     
    theorem four (m h : Nat) (g : h = 0  \/  h >= 5)
        (a : h <= m) (j : m <= 4) : h = 0 := by omega
     
    theorem six (m h : Nat) (a : h >= 5) (j : h <= m)
        (k : m <= 6) (p : m%2=0) :
        m = 6  /\  (h = 6  \/  h = 5) := by omega
     
    theorem split (m a b : Nat) (i : m = a+b)
        (x : 3 <= a) (y : 3 <= b) (l : m <= 6) :
        a = 3  /\  b = 3 := by omega
     
    theorem singleCorner (j a : Nat) (h : a = 2*j)
        (g : a <= 2) (i : a > 0) : j = 1 := by omega
     
    theorem projection (h m n w : Bool) (a : (h ^^ m ^^ n) = w)
        (b : w = false) : h = (m ^^ n) := by
      cases h <;> cases m <;> cases n <;> simp_all
    #print axioms cutSmall
    #print axioms edgeMask
    #print axioms four
    #print axioms six
    #print axioms split
    #print axioms singleCorner
    #print axioms projection
    end S655

