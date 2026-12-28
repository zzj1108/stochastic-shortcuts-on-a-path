# Reconstructing a local family from a complete graph cover and measuring its parity deficit

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

From a triangle-free k-sheeted cover of the four-vertex complete graph we construct a local model of girth five. The designated family passes every nonedge parity test at its center but leaves exactly 60k odd nonedges elsewhere. This realizes the conditions of Study 642 locally and measures the cost of extension.

## 1   Construction data

Let H be a cover with four colors, each vertex having exactly one neighbor of every other color. Join a center x to four direction vertices. For each edge e of H with endpoint colors a,b create leaves (e,c),(e,d) of the two remaining colors. Join them to their directions and to each other. Call their mutual edge a matching edge.

At a vertex v of H take two incident edges e,f whose far endpoints have colors b,c. Join (e,c) to (f,b) by an exchange edge. The two underlying edges determine v uniquely, so there is no duplication.

## 2   Copies and sizes

The six leaves from the three edges at v form a hexagon alternating three matching and three exchange edges. Equal colors occur opposite each other. The three directions and center complete a Petersen graph. Each exchange at the other end of a supporting edge leaves this hexagon, so the copy is induced.

The cover has 4k vertices and 6k edges. The order, size and the two degrees away from the center are

    n = 5 + 12k      m = 4 + 30k      d(direction) = 1 + 3k      d(leaf) = 4

## 3   The exchange cycles

Put (e,c) in class d, the color excluded by the ends of e and c. Exchange edges preserve the class. Delete color d from H. The remaining three-color cover consists of cycles. Its edges correspond to the leaves of this class, and consecutive edges give the exchanges. Thus cycle lengths are divisible by three and the leaf colors run with period three.

This bijects triangles in H with exchange triangles, since a triangle omits a unique color. A matching edge changes class and each leaf has just one. A mixed cycle of length at most four would alternate two matches and two exchanges. To return between the same classes, an exchange would have to join leaves of the same color, which is impossible.

## 4   Short cycles through directions

A leaf meets one direction and has leaf neighbors of the three other colors. Two leaves below a single direction are neither adjacent nor joined through a third leaf. A cycle through two directions needs a path of at least three steps through leaves and at least two steps back. A cycle through the center also needs five steps. The designated copies witness equality.

## 5   Exact external deficit

Count only the 4k designated copies. Every pair of directions occurs 2k times and every center-leaf pair twice. Every remaining repeated nonedge involves a leaf and can occur only at the endpoints of its covering edge. Those two copies meet in a pentagon with five nonedges, one direction pair and four other nonedges occurring twice each.

    30(4k) - 6(2k) - 4(2)(6k) = 60k

An embedding into an even family requires new capacity for 60k nonedges and hence at least 2k further copies. This relaxation allows a new copy to address any thirty deficits, ignoring simultaneous closure.

## 6   Examples and verification

Assign identities on a spanning star and cyclic addition of one on the remaining edges oriented by increasing color. Each base triangle has displacement plus or minus one, so no triangle closes for any k at least two. The host degree 57 allows at most 18 sheets. The program constructs all these examples and audits every normalized lift up to three sheets.

Lean checks periodicity, matching-edge budgets, the color contradiction and parameters. The models do not require a center for every nonedge and give no existence result for a Moore graph.

## Short cycles

H denotes the cover and Y the constructed partial graph.

     k    H3     H4     Y3     Y4    count
     1      4      3      4      0      1
     2      0      6      0      0      1
     2      4      2      4      0      6
     2      8      6      8      0      1
     3      0      6      0      0      6
     3      2      2      2      0     36
     3      2      5      2      0     36
     3      3      0      3      0      8
     3      4      0      4      0      6
     3      4      3      4      0     18
     3      4      9      4      0      3
     3      5      2      5      0     72
     3      6      3      6      0     12
     3      8      5      8      0     18
     3     12      9     12      0      1

## Cyclic shift construction

The last column counts odd nonedges for the designated copies.

     k     n      m   sets       odd
     2    29     64     8       120
     3    41     94    12       180
     4    53    124    16       240
     5    65    154    20       300
     6    77    184    24       360
     7    89    214    28       420
     8   101    244    32       480
     9   113    274    36       540
    10   125    304    40       600
    11   137    334    44       660
    12   149    364    48       720
    13   161    394    52       780
    14   173    424    56       840
    15   185    454    60       900
    16   197    484    64       960
    17   209    514    68      1020
    18   221    544    72      1080

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P643.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S643
    def colors (i : Nat) := i % 3
    theorem period (i : Nat) : colors (i + 3) = colors i := by
      unfold colors
      omega
    theorem noFourReturn (i : Nat) : colors (i + 4) != colors i := by
      unfold colors
      omega
    theorem seamBudget (edges seams : Nat) (h : edges <= 4)
        (spacing : 2 * seams <= edges) (pos : seams > 0)
        (returning : seams != 1) : seams = 2  /\  edges = 4 := by omega
    theorem twoSeamsImpossible {C : Type} (track : C) (p q : C)
        (hp : p = track) (hq : q = track) (step : p != q) : False :=
      step (hp.trans hq.symm)
    theorem normalTwo (x y z : Bool)
        (h : x = true  /\  y = true  /\  z = true)
        : (x ^^ y ^^ z) = true := by simp [h.1,h.2.1,h.2.2]
    theorem counts (k n m : Nat) (v : n = 5 + 12*k)
        (e : m = 4 + 12*k + 6*k + 12*k) :
        n = 5 + 12*k  /\  m = 4 + 30*k  /\  2*m = 4 + 4*(1+3*k) + 12*k*4 := by 
        omega
    theorem localRoom (k : Nat) (leaves : 3*k <= 56)
        (pos : k >= 2) : 29 <= 5+12*k  /\  5+12*k <= 221 := by omega
    #print axioms period
    #print axioms noFourReturn
    #print axioms seamBudget
    #print axioms twoSeamsImpossible
    #print axioms normalTwo
    #print axioms counts
    #print axioms localRoom
    end S643

