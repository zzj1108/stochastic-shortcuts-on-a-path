# Rigidity of small common covers and the 464 odd-table threshold

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree 57 Moore graph the number B of odd tables is zero or at least 464. We first prove a vanishing theorem independent of edge counts. If the direction matrix is symmetric and shares a vertex cover of size at most 29 with the odd-table graph, both graphs vanish.

## 1   The interior remainder

Write A for adjacency, H for parity of even transport counts, and D for AH restricted to host edges. Let W be the given cover. Extend the recovered S from Studies 663 and 664 by zero. It uses only host edges, has even margins and satisfies D equal to S plus its transpose. On exterior rows and interior columns H agrees with AS. Over the binary field put

    R = H + AS + S^t A + S + S^t

Both cross blocks of R and the exterior principal block vanish. With U the all-ones matrix the Moore parameters and Study 639 give

    A^2=A+U       AHA=0       US=0       S^t U=0
    A R A = A^2 S A + A S^t A^2 + A S A + A S^t A = 0

The last equality uses the column sums, which interior support alone would not supply. For each i choose an exterior private neighbor p(i). At p(i),p(j) the left side reads exactly entry i,j of R. Thus R vanishes.

## 2   Two readings of a direction

On a host edge H vanishes. So do AS and its transpose since adjacent points have no common neighbor. Hence S is symmetric and D vanishes. The remaining relation is

    H=AS+SA       AH=AS+ASA

Fix a host edge xy. Here ASA sums directed S edges starting next to x and ending next to y. If the start differs from y and the end differs from x, there would be a quadrangle. Coincident intermediate vertices are impossible. The remaining edges start at y or end at x.

Each group sums to zero and the shared term yx must be counted once in their union. Thus ASA reads S on this edge. Consequently D read from AH equals S. Combining with the first reading forces S and H to vanish.

## 3   Removing the cover hypothesis

For a positive odd-table count at most 462, Study 662 supplies a common cover of at most 28 points by a rectangular product bound and direction counting. It also gives symmetry of D. The first two sections contradict this. Study 651 proves B even, leaving 464 as the next candidate.

This controls parity deviations. If all tables are even the binary method admits the zero matrix and numerical deviations require further work. No construction at equality is asserted.

## 4   Verification scope

Lean proves bilateral detection from interior list readings and checks edge combination and even rounding. The matrix derivation and girth arguments are textual. The program constructs S on each fundamental cycle of the degree three and seven graphs and checks edge recovery and bilateral annihilation. These cycles span the even subgraph space, so linear testing covers both cycle spaces.

## Operator test on fundamental cycles

Test bilateral annihilation and edge recovery for each chord of a breadth-first tree.

      d   cycle    wtH/2     count
      3       5       10         6
      7       5       50       126

## From cover to detection

Private rows outnumber the companion pool. The last column counts available unordered pairs.

       w  private       pool     gap     pairs
       2       56          0      56         1
       3       55          1      54         3
       4       54          2      52         6
       5       53          3      50        10
       6       52          4      48        15
       7       51          5      46        21
       8       50          6      44        28
       9       49          7      42        36
      10       48          8      40        45
      11       47          9      38        55
      12       46         10      36        66
      13       45         11      34        78
      14       44         12      32        91
      15       43         13      30       105
      16       42         14      28       120
      17       41         15      26       136
      18       40         16      24       153
      19       39         17      22       171
      20       38         18      20       190
      21       37         19      18       210
      22       36         20      16       231
      23       35         21      14       253
      24       34         22      12       276
      25       33         23      10       300
      26       32         24       8       325
      27       31         25       6       351
      28       30         26       4       378
      29       29         27       2       406

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P665.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S665
    theorem remove (a b c d : Bool) :
        (((a ^^ b) ^^ (c ^^ d)) ^^ (a ^^ c) ^^ (b ^^ d)) = false := by
      cases a <;> cases b <;> cases c <;> cases d <;> decide
    def dot {I : Type} (xs : List I) (f : I  ->  Bool) : Bool :=
      match xs with
      | [] => false
      | i :: t => f i ^^ dot t f
    theorem detect {I V : Type} (rows : V  ->  List I) (p : I  ->  V)
        (R : I  ->  I  ->  Bool) (h : forall  i, rows (p i) = [i])
        (kill : forall  x y, dot (rows x) (fun i => dot (rows y) (R i)) = false) :
        forall  i j, R i j = false := by
      intro i j
      have e := kill (p i) (p j)
      simpa [h,dot] using e
     
    theorem edge (s t d left right : Bool)
        (r : (s ^^ t) = false) (split : d = (s ^^ t))
        (geom : d = (left ^^ right ^^ s))
        (a : left = false) (b : right = false) : s = false  /\  d = false := by
      rw [r] at split
      rw [a,b,split] at geom
      exact <by simpa using geom.symm, split>
     
    theorem gap (B : Nat) (ev : B%2=0)
        (sparse : 0 < B  ->  B <= 462  ->  exists  s : Bool, s = true  /\  s = 
        false) :
        B = 0  \/  464 <= B := by
      by_cases b : 0 < B  /\  B <= 462
      * obtain <s,x,y> := sparse b.1 b.2
        simp [x] at y
      * omega
    #print axioms remove
    #print axioms detect
    #print axioms edge
    #print axioms gap
    end S665

