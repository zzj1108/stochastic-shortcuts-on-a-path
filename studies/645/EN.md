# Pentagon estimates with internal centers and a budget for exceptional directions

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Consider a hypothetical degree-57 Moore graph of diameter two with even nonedge multiplicities and equality between the transposition total and even permutation count in each separated table. A pointwise estimate connects the number of remote vertices reached by copies to the internal degree of each such vertex. The cost is a small set of saturated directions.

## 1   From the sign matrix to support

Let S be the vertex union of all Petersen copies, of size s. Write q(x) for the number of host neighbors in S, possibly larger than the union degree. Let R(v) consist of vertices at distance two from v sharing a copy with v. Write r for its size.

Nonedge multiplicity p and the even count e sum to 1540. Thus e is even throughout and Sections 1–3 of Study 638 give a real signed adjacency matrix G, symmetric or skew. Write M for the matching sign matrix to avoid confusion with swap counts.

    M = G^t G - 57I        Q = M^2 - 55M - 3192I
    Q(uv) = -2p(uv)M(uv)       (uv a nonedge)

The second line sums 55 positive concurrent signs and 3080 separated signs. M is a unit on each nonedge and Q commutes with G. The partners of Study 644 are exactly R.

## 2   Using internal centers

Fix v in S and initially assume r at most 54. Any copy supplies six remote points. Call a neighbor w exceptional when q(w) is at least 57 minus r. Write E for their number.

At a nonexceptional w there are more than r exterior neighbors and hence at least three. Two paths from a third such neighbor show that outgoing edge ratios to the exterior are constant. Each partner hits at most one position in the neighborhood of w, leaving an untouched exterior point.

Expansion along the path from v through w to that point identifies the ratio on v,w with the same constant. Thus every exterior neighbor z satisfies the following identity. Only the endpoints use support information. Membership of w in S is immaterial.

    sum_{j in R(v) cap N(z)} Q(vj)G(jz) = 0

## 3   Bounding the exceptional set

The 57 directions at v each have 56 second-layer positions. They are disjoint by girth and exhaustive by diameter. In direction w exactly q(w) minus one positions lie inside S because v itself belongs to S. Thus

    sum_{w in N(v)} (q(w)-1) = s-1-q(v)
    E(56-r) <= s-1-q(v)

Even when an entire direction is occupied to prevent a reference path, these positions cannot be charged in another direction.

## 4   Four unavailable partners on a pentagon

Fix u in R(v) with center c. Take the 56 neighbors z of u other than c, with their corresponding centers w. At most q(u) minus one are internal z, and at most E have exceptional centers. Every remaining z must meet another partner by cancellation.

At least two other partners lie below c. If just two leaves below c occurred on copies through vc, all these copies would share the whole star at c. Leaves at c in another branch of that star could not repeat, contrary to parity by the closure result of Study 640. Partners in the same branch as u share only c with u.

Moreover, a copy on v,u gives two neighbors of u on its remote hexagon. They have no common neighbor with u and neither lies below c. Four points in addition to u are therefore unavailable.

    56 <= q(u)-1 + E + r-5         q(u)+r+E >= 62

## 5   A low-multiplicity consequence

If v lies in only eight copies, every remote point repeats at least twice and r is at most 24. If s is at most 160, Study 642 gives q(v) at least four. Hence E is at most four and every partner has q(u) at least 34.

Each internal neighbor leads to at least three more internal points, disjoint between directions. Thus s is at least one plus four times q(u), already 137. One may now test the high internal degrees of all the partners together.

## 6   Scope

Lean checks the reference argument, exceptional budget, charging and numerical consequences. The program checks second-layer partitions at every root of small examples. The sign interpretation and identification of four unavailable partners are geometric arguments.

## Exceptional directions and partner degrees

Pairs give the exception cap and the internal degree floor of each partner.

      r   cost   E57  b57  E100 b100  E160 b160  E220 b220
     12    44     1   49     2   48     3   47     4   46 
     13    43     1   48     2   47     3   46     5   44 
     14    42     1   47     2   46     3   45     5   43 
     15    41     1   46     2   45     3   44     5   42 
     16    40     1   45     2   44     3   43     5   41 
     17    39     1   44     2   43     3   42     5   40 
     18    38     1   43     2   42     4   40     5   39 
     19    37     1   42     2   41     4   39     5   38 
     20    36     1   41     2   40     4   38     5   37 
     21    35     1   40     2   39     4   37     6   35 
     22    34     1   39     2   38     4   36     6   34 
     23    33     1   38     2   37     4   35     6   33 
     24    32     1   37     2   36     4   34     6   32 
     25    31     1   36     3   34     5   32     6   31 
     26    30     1   35     3   33     5   31     7   29 
     27    29     1   34     3   32     5   30     7   28 
     28    28     1   33     3   31     5   29     7   27 
     29    27     1   32     3   30     5   28     7   26 
     30    26     2   30     3   29     5   27     8   24 
     31    25     2   29     3   28     6   25     8   23 
     32    24     2   28     3   27     6   24     8   22 
     33    23     2   27     4   25     6   23     9   20 
     34    22     2   26     4   24     7   21     9   19 
     35    21     2   25     4   23     7   20    10   17 
     36    20     2   24     4   22     7   19    10   16 
     37    19     2   23     5   20     8   17    11   14 
     38    18     2   22     5   19     8   16    11   13 
     39    17     3   20     5   18     9   14    12   11 
     40    16     3   19     5   17     9   13    13    9 
     41    15     3   18     6   15    10   11    14    7 
     42    14     3   17     6   14    11    9    15    5 
     43    13     4   15     7   12    11    8    16    4 
     44    12     4   14     7   11    12    6    17    4 
     45    11     4   13     8    9    14    4    19    4 
     46    10     5   11     9    7    15    4    21    4 
     47     9     5   10    10    5    17    4    23    4 
     48     8     6    8    11    4    19    4    26    4 
     49     7     7    6    13    4    22    4    30    4 
     50     6     8    4    15    4    25    4    35    4 
     51     5    10    4    19    4    31    4    43    4 
     52     4    13    4    23    4    38    4    53    4 
     53     3    17    4    31    4    51    4    57    4 
     54     2    26    4    47    4    57    4    57    4 

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P645.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S645
    theorem reference {\u03b1 : Type} (h : \u03b1  ->  Int)
        (W : \u03b1  ->  Prop) (i : Int) (y : \u03b1)
        (hy : W y) (ref : i = h y)
        (common : forall  a b, W a  ->  W b  ->  h a = h b) :
        forall  z, W z  ->  i = h z :=
      fun z hz => ref.trans (common y z hy hz)
     
    theorem exteriorSum {\u03b1 : Type} (f : \u03b1  ->  Int) (z : \u03b1)
        (lhs : Int) (cancel : lhs = 0) (expansion : lhs = 0 - f z) :
        f z = 0 := by omega
     
    theorem maximumLoss (q r e others bad jumps : Nat)
        (budget : 56 <= bad + jumps + others)
        (a : bad + 1 <= q) (b : jumps <= e)
        (c : others + 5 <= r) : 62 <= q + r + e := by omega
     
    theorem centerTest (r inside q : Nat) (lim : 2 <= r  /\  r <= 54)
        (h : q <= 57) (a : q < 57-r)
        (b : inside <= r) :
        3 <= 57-q  /\  inside < 57-q := by omega
     
    theorem branches (s q e t r : Nat)
        (h : q + t + 1 = s) (j : e * (56-r) <= t) :
        e * (56-r) + q + 1 <= s := by omega
     
    theorem lowRow (s q e r : Nat) (small : s <= 160)
        (h : e * (56-r) + 5 <= s) (l : r <= 24)
        (j : 62 <= q + r + e) : 34 <= q := by
      have p : 32 <= 56-r := by omega
      have z := Nat.mul_le_mul_left e p
      omega
     
    theorem support (s : Nat) (q : Nat) (h : q >= 34)
        (g : 4*q+1 <= s) : s >= 137 := by omega
    #print axioms reference
    #print axioms exteriorSum
    #print axioms maximumLoss
    #print axioms centerTest
    #print axioms branches
    #print axioms lowRow
    #print axioms support
    end S645

