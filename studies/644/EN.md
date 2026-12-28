# A singleton obstruction for commuting matrices on pentagons

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

We study real matrices on a regular Moore graph of degree d, girth five and diameter two. Commutation with a signed adjacency matrix imposes a local degree-sum bound on the nonedge support. The proof uses a clean reference path beside a two-step path and requires no connectivity of the exterior.

## 1   Local support theorem

Let G have entries plus or minus one on edges and zero elsewhere, with transpose equal to itself or its negative. Let Q be symmetric and commute with G. Let R(v) be the nonneighbors other than v with nonzero entry in row v. Let S contain every vertex with nonempty R, allowing enlargement. Write q(x) for the number of neighbors in S and r for the size of R(v).

Take u in R(v) with common neighbor c. If each exterior neighbor w of v satisfies the first line, the second follows.

    d - q(w) >= 3        d - q(w) > r
    q(u) + q(v) + r >= d + 2 [c in S]

Brackets denote an indicator. Nonedge entries may have either sign. Their absolute sizes are irrelevant.

## 2   Eliminating edge entries

For a directed edge ab let h(a,b) be the ratio of its Q entry to its G entry. Expand commutation along a two-step path a,w,b. The unique center supplies the ordinary edge terms. Their difference is balanced by the two nonedge sums. No diagonal entry occurs.

    G(aw)G(wb)(h(aw)-h(wb))
      sum_{i in R(b) cap N(a)} G(ai)Q(ib) - sum_{j in R(a) cap N(b)} Q(aj)G(jb)

When both endpoints lie outside S the right side vanishes. For two exterior neighbors of w choose a third exterior neighbor as a common start and reach each endpoint in turn. Both outgoing ratios at w equal the same incoming ratio. This works also in the skew case.

Now let w be an exterior neighbor of v. Each partner meets at most one neighbor of w by absence of squares. Since the exterior degree exceeds r, some exterior neighbor y meets no partner. The path v,w,y identifies h(v,w) with the common ratio.

## 3   Excluding a single hit

Expand again along v,w,z for any other exterior neighbor z. The left side and first sum vanish. If z meets u it must meet another element of R(v). A lone summand is a nonzero real times a unit and cannot disappear.

Unequal magnitudes permit a stronger test. An entry larger in absolute value than the sum of the other magnitudes at the same z gives the same contradiction by the triangle inequality. The singleton version uses only support data and suits discrete counting.

## 4   Charging each pentagon

Range z over the neighbors of u other than c. It is nonadjacent to v by uniqueness of c. Its center w with v differs from c by triangle exclusion. Distinct z have distinct w by square exclusion with u. This gives d minus one pentagons v,w,z,u,c.

At most q(u) minus the indicator of c have z inside S, with the analogous bound for w. Each remaining z needs another partner. Each additional partner shares at most one neighbor with u. Consequently

    d - 1 <= q(u) + q(v) - 2 [c in S] + r - 1

This proves the result. If v has no exterior neighbor the count remains valid since all w are already in S.

## 5   Application to copy weights

Take d equal to 57, with Q supported on nonedges exactly where Petersen copies occur, and S their vertex union. Then c lies inside S. Under even multiplicities the union has minimum degree at least four by Study 642. For an exterior w each internal neighbor and four of its union neighbors use five positions. These groups are disjoint by girth.

    5q(w) <= size(S)

If the support has at most 160 vertices and r is at most 24, exterior degree is at least 25 and the degree sum is at least 35. This application requires the commuting matrix in addition to even nonedge multiplicity.

## 6   Verification

Lean checks the common incoming edge argument, singleton contradiction, empty slots and charging. The program reconstructs the pentagon matchings at every nonedge of the degree-three and degree-seven examples. The matrix expansion and interpretation of support are proved here.

## A fan of pentagons

Degree-seven example. Last column counts common neighbors of w and u.

      v   w   z   u   c    codeg
      2   3   4   0   1      1
      2  27  25   0   1      1
      2  32  30   0   1      1
      2  37  35   0   1      1
      2  42  40   0   1      1
      2  47  45   0   1      1

## Singleton and empty slots

Shown are the exterior degree cap and degree-sum floor with internal center.

      r    max(q)    min(qsum)      tests
      2        54           57        110
      4        52           55        212
      6        50           53        306
      8        48           51        392
     10        46           49        470
     12        44           47        540
     14        42           45        602
     16        40           43        656
     18        38           41        702
     20        36           39        740
     22        34           37        770
     24        32           35        792
     26        30           33        806
     28        28           31        812
     30        26           29        810
     32        24           27        800
     34        22           25        782
     36        20           23        756
     38        18           21        722
     40        16           19        680
     42        14           17        630
     44        12           15        572
     46        10           13        506
     48         8           11        432
     50         6            9        350
     52         4            7        260
     54         2            5        162
     56         0            3         56

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P644.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S644
    theorem commonOutgoing {V : Type} (W : V  ->  Prop)
        (e : Int) (r : V  ->  Int)
        (rule : forall  x y, W x  ->  W y  ->  x != y  ->  e * r x = r y)
        (third : forall  x y, W x  ->  W y  ->  x != y  -> 
           exists  z, W z  /\  z != x  /\  z != y) :
        forall  x y, W x  ->  W y  ->  r x = r y := by
      intro x y a b
      by_cases h : x = y
      * rw [h]
      obtain <z,c,d,f> := third x y a b h
      exact (rule z x c a d).symm.trans (rule z y c b f)
     
    theorem oneError (a b c g err : Int) (unit : g = 1  \/  g = -1)
        (clean : a = b) (equal : b = c) (test : g*(a-c) = err)
        (nz : err != 0) : False := by
      rcases unit with h|h <;> rw [h] at test <;> omega
     
    theorem cleanSlot (d q r hit : Nat) (small : q + r < d)
        (bound : hit <= r) : hit < d-q := by omega
     
    theorem blocked (d qv qu r badZ badW dup : Nat)
        (exhaust : d-1 <= badZ + badW + dup)
        (u : badZ + 1 <= qu) (v : badW + 1 <= qv)
        (p : dup + 1 <= r) : d + 2 <= qu + qv + r := by omega
     
    theorem generalBound (d qv qu r a b c : Nat)
        (h : d-1 <= a+b+c)
        (i : a <= qu) (j : b <= qv) (k : c+1 <= r) :
        d <= qu+qv+r := by omega
     
    theorem degree57 (s r qv qu : Nat) (exterior : 5 * (57-r) <= s  \/ 
        59 <= qv + qu + r) (small : s <= 160) (low : r <= 24) :
        35 <= qv+qu := by omega
    #print axioms commonOutgoing
    #print axioms oneError
    #print axioms cleanSlot
    #print axioms blocked
    #print axioms generalBound
    #print axioms degree57
    end S644

