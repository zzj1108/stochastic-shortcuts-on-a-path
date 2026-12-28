# Integer second moments of remote incidence and a conditional bound of 98 copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two, suppose each nonedge has even copy multiplicity and each separated table has as many transpositions in total as even permutations. Then the Petersen count P is at least 98. An integer tangent tests all the internal degree requirements on remote points at once.

## 1   Repetition supplies a third neighbor

Use the notation of Study 645. The union S has s vertices and q counts neighbors inside S. At a fixed vertex v let R consist of its nonneighbors sharing a copy with it, with size r. Each copy containing v and a given u in R gives two neighbors of u in R along its remote hexagon.

Even multiplicity supplies two such copies. Identical neighbor pairs would give an intersection containing v and three of its nonneighbors, contrary to the proper closure lemma of Study 640. Thus R induces minimum degree at least three.

## 2   Sharpening the pentagon count

Assume r at most 54. Let E count neighbors w of v with q(w) at least 57 minus r. In assigning partners to the 56 pentagons at u, Study 645 excludes u itself and at least two others in its branch. We can exclude at least three adjacent partners since adjacent points have no common neighbor. These groups are disjoint.

    56 <= q(u)-1 + E + r-6        E(56-r) <= s-1-q(v)

Given an upper bound L on s, the inequality q(v) at least four gives a common floor b at every u.

    q(u) >= b = 63-r-floor((L-5)/(56-r))

## 3   Taking moments inside the support

For y in S other than v let c(y) count its neighbors in R. The omitted vertex v has none. Reversing the summation gives a first moment floor. The second factorial moment counts ordered distinct remote pairs with an internal center. At least 3r ordered pairs are ruled out by adjacency.

    sum c(y) >= r b        sum c(y)(c(y)-1) <= r(r-4)

Every integer c and nonnegative integer k satisfy the following relation, retaining the correction from integrality.

    (c-k)(c-k-1) >= 0
    2k r b <= r(r-4) + (L-1) k(k+1)

The last inequality works simultaneously for all s up to L. Increasing k by one changes the left minus right by twice rb less twice (L-1)(k+1). We may therefore take the floor of rb divided by L minus one.

## 4   Two finite certificates

Every used vertex has at least six remote points. The first test sets L to 60 and ranges r from 6 to 48. The second sets L to 122 and ranges from 6 to 42. The appendix lists the integer gaps. Each is strictly positive, contradicting the necessary inequality.

Each copy contributes six remote points and each point repeats at least twice. Thus r is at most three times the incidence t at v. Also t is even since each copy contributes three pairs in the neighborhood of v and each pair has even multiplicity.

    s <= 60    implies r >= 49    implies t >= 18
    s <= 122   implies r >= 43    implies t >= 16

## 5   Combining the bounds

Study 639 at baseline 1540 gives s at least 57. This is the first use of that global fact here. For s over 122 the uniform eightfold bound of Study 642 suffices. Every copy counts ten times on vertices, giving

    10P >= min(57*18, 61*16, 123*8) = 976

Rounding gives P at least 98. The minimum comes from three relaxations and provides no evidence for realizability. An odd nonedge would remove the guarantee of a third neighbor.

## 6   Verification scope

Lean kernel checks cover all 80 gaps, the final case split, the integer product sign and neighbor union. The program also reports threshold changes through support 240. The passage from closure, commutation and multiplicity to moment bounds is proved above.

## Integer tangent certificates

A positive gap excludes this row and smaller supports for the same r.

       s    r     E      b     k       gap
      60    6     1     56     5      1578
      60    7     1     55     6      2121
      60    8     1     54     7      2712
      60    9     1     53     8      3339
      60   10     1     52     8      4012
      60   11     1     51     9      4711
      60   12     1     50    10      5414
      60   13     1     49    10      6133
      60   14     1     48    11      6856
      60   15     1     47    11      7557
      60   16     1     46    12      8268
      60   17     1     45    12      8935
      60   18     1     44    13      9602
      60   19     1     43    13     10219
      60   20     1     42    14     10810
      60   21     1     41    14     11361
      60   22     1     40    14     11854
      60   23     1     39    15     12313
      60   24     1     38    15     12720
      60   25     1     37    15     13065
      60   26     1     36    15     13348
      60   27     1     35    16     13571
      60   28     1     34    16     13744
      60   29     2     32    15     12955
      60   30     2     31    15     12960
      60   31     2     30    15     12903
      60   32     2     29    15     12784
      60   33     2     28    15     12603
      60   34     2     27    15     12360
      60   35     2     26    15     12055
      60   36     2     25    15     11688
      60   37     2     24    15     11259
      60   38     3     22    14      9726
      60   39     3     21    13      9191
      60   40     3     20    13      8622
      60   41     3     19    13      7999
      60   42     3     18    12      7344
      60   43     4     16    11      5671
      60   44     4     15    11      4972
      60   45     5     13     9      3375
      60   46     5     12     9      2694
      60   47     6     10     7      1255
      60   48     6      9     7       632
     122    6     2     55     2       582
     122    7     2     54     3       795
     122    8     2     53     3      1060
     122    9     2     52     3      1311
     122   10     2     51     4      1600
     122   11     2     50     4      1903
     122   12     2     49     4      2188
     122   13     2     48     5      2493
     122   14     2     47     5      2810
     122   15     2     46     5      3105
     122   16     2     45     5      3378
     122   17     3     43     6      3469
     122   18     3     42     6      3738
     122   19     3     41     6      3981
     122   20     3     40     6      4198
     122   21     3     39     6      4389
     122   22     3     38     6      4554
     122   23     3     37     7      4701
     122   24     3     36     7      4840
     122   25     3     35     7      4949
     122   26     3     34     7      5028
     122   27     4     32     7      4699
     122   28     4     31     7      4704
     122   29     4     30     7      4679
     122   30     4     29     7      4624
     122   31     4     28     7      4539
     122   32     4     27     7      4424
     122   33     5     25     6      3861
     122   34     5     24     6      3690
     122   35     5     23     6      3493
     122   36     5     22     6      3270
     122   37     6     20     6      2577
     122   38     6     19     5      2298
     122   39     6     18     5      2025
     122   40     7     16     5      1330
     122   41     7     15     5      1003
     122   42     8     13     4       352

## Necessary thresholds

Each row starts an interval of constant remote lower bound.

       s   min r   min t    lower P
      57      49      18        103
      61      48      16         98
      75      47      16        120
      85      46      16        136
      93      45      16        149
     107      44      16        172
     122      43      16        196
     131      42      14        184
     142      41      14        199
     161      40      14        226
     175      39      14        245
     185      38      14        259
     196      37      14        275
     217      36      12        261
     236      35      12        284

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P646.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S646
    def floorDeg (s r : Nat) := 63 - r - (s-5)/(56-r)
    def slope (s r : Nat) := r * floorDeg s r / (s-1)
    def gapTest (s r : Nat) : Bool :=
      let b := floorDeg s r
      let k := slope s r
      decide (r*(r-4)+(s-1)*k*(k+1) < 2*k*r*b)
     
    theorem certA : forall  i : Fin 43, gapTest 60 (i.val+6) = true := by decide 
        +kernel
    theorem certB : forall  i : Fin 37, gapTest 122 (i.val+6) = true := by decide 
        +kernel
     
    theorem integerGap (z : Int) : 0 <= z*(z-1) := by
      by_cases h : z <= 0
      * exact Int.mul_nonneg_of_nonpos_of_nonpos h (by omega)
      * exact Int.mul_nonneg (by omega) (by omega)
     
    theorem threeNeighbors (a b overlap : Nat)
        (x : a = 2) (y : b = 2) (h : overlap <= 1) :
        3 <= a+b-overlap := by omega
     
    theorem incidence (hits cap low : Nat)
        (h : hits <= cap) (j : low <= hits) (g : cap < low) : False := by omega
     
    theorem gap (s p : Nat) (hs : s >= 57)
        (a : s <= 60  ->  18*s <= 10*p)
        (b : s <= 122  ->  16*s <= 10*p)
        (c : 8*s <= 10*p) : p >= 98 := by omega
    #print axioms certA
    #print axioms certB
    #print axioms integerGap
    #print axioms threeNeighbors
    #print axioms incidence
    #print axioms gap
    end S646

