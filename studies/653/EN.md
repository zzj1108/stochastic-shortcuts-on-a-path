# At least 128 exceptional tables at every even baseline

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two fix a nonnegative even b below 3080. At least 128 nonedges have even transport count e different from b. Deviations may have either sign and no table balance is assumed. We compress the possible endpoints twice and then use a signed sum identity on host edges.

## 1   Two graphs and a conservation law

Write f for e minus b on nonedges. Its nonzero entries form the edges of a defect graph D of size B on the s active vertices S. Use r(v) for defect degree and q(v) for the number of host neighbors in S. An odd table suffices by Study 652. Assume all e even and B at most 127. By Study 639

    57 <= s <= 2B <= 254

Study 638 gives a symmetric or skew signed adjacency G. With M the matching sign matrix the following Q commutes with G and has nonedge support D. Commutation on each host edge xy gives the second line by cancellation of paired direction signs.

    Q = M^2 - (2b-3025) M - 3192I        Q(uv) = 2f(uv) M(uv)
    sum_{z in N(y) except x} f(xz) = sum_{z in N(x) except y} f(yz)

The entry formula applies only on nonedges. No positivity is implicit in the second line. We use only that a nonzero sum needs a nonzero term and a vanishing sum cannot have just one.

## 2   Allowing the center to lie outside

Fix a defect edge vu and write r for r(v), initially at most 11. Mark a direction w of v exceptional if 57 minus q(w) is at most the larger of r and two. The second-layer partition bounds their number E.

    E(56-max(r,2)) <= s-1-q(v)

By the reference-path argument of Study 645 every exterior z below a nonexceptional direction that meets u must meet another partner. This needs only commutation and nonedge support. It uses neither copies nor an exterior intermediate vertex.

Of the 56 pentagons on vu, at most q(u) have an internal vertex next to u, at most E use exceptional directions and at most r minus one can be charged to other partners. Hence

    q(u) + r + E >= 57

## 3   First compression

For r at most 11 we have E at most five, so all partners belong to W, the vertices in S with q at least 41. Seven such internal neighborhoods have union at least seven times 41 minus 21, above 254. Thus the size w of W is at most six.

Outside W let h count vertices with r at least 12 and l the rest. Each of the latter supplies at least one edge to W and they form an independent set. Each of the former retains at least six edges outside W, all to the former group. The two charges are disjoint.

    B >= l+3h        s+2h <= B+w <= 133

## 4   Second compression and two stars

Reset the threshold to r at most seven. Now s is at most 133, E at most two and each partner has q at least 48. Redefine W by this floor. Three such neighborhoods cover at least 141 points, so w is at most two. Now h counts defect degrees at least eight outside W, still retaining at least six edges there.

    s + 2h <= 129        h <= 36

If W is empty all vertices count toward h, impossible. With just one member its at least 48 internal host neighbors cannot take it as a defect partner and all count toward h, also impossible. Thus W consists of two points a,b'.

Their internal neighborhoods cover at least 95 vertices, so h is at most 17. Removing the other hub and high defect degrees from the internal neighborhood of a leaves at least 30 vertices. Each such v has only one partner, b'. The reverse holds as well. Section 2 at r equal to one now raises both hub degrees q to at least 54.

## 5   The additional positions that cannot be saved

For each such v take its center c with b'. Apply conservation at vc. The v side has the sole nonzero term f(vb'), so some y adjacent to v other than c has nonzero f(cy). If y differs from a it lies outside both hub neighborhoods, by triangle exclusion at a and uniqueness of the center with b'.

If the first witness is a itself, then c differs from a and a misses b'. Apply conservation at va. The v side vanishes and the a side contains nonzero f(ac), so another nonzero f(ay') is required. This y' meets v and differs from a,c, again outside both neighborhoods.

Every witness belongs to S. Distinct v cannot share a witness without a square through a. The two neighborhoods occupy at least 107 positions and at least 54 minus one minus h additional positions are needed. Thus

    160-h <= s <= 129-2h

This contradiction proves the bound of 128.

## 6   Scope and checks

At b equal to 1540 at least 128 tables have nonzero sum of copy multiplicity and swap correction. The correction alone could account for them. Lean verifies the compressions, singleton cancellation and final capacity. The program checks witness geometry in degrees three and seven. The matrix and charged sets are constructed above.

## Two compression rounds

Cost is the number of second-layer positions per exception.

       s    r   cost     E      q    cap
     254    1     54     4     52      6
     254    2     54     4     51      6
     254    3     53     4     50      6
     254    4     52     4     49      6
     254    5     51     4     48      6
     254    6     50     5     46      6
     254    7     49     5     45      6
     254    8     48     5     44      6
     254    9     47     5     43      6
     254   10     46     5     42      6
     254   11     45     5     41      6
     133    1     54     2     54      2
     133    2     54     2     53      2
     133    3     53     2     52      2
     133    4     52     2     51      2
     133    5     51     2     50      2
     133    6     50     2     49      2
     133    7     49     2     48      2

## Capacity of exterior witnesses

Initial and improved leaf counts, then the final excess.

       s     h    base   raised    excess
      95    17      30       36        48
      96    16      31       37        48
      97    16      31       37        47
      98    15      32       38        47
      99    15      32       38        46
     100    14      33       39        46
     101    14      33       39        45
     102    13      34       40        45
     103    13      34       40        44
     104    12      35       41        44
     105    12      35       41        43
     106    11      36       42        43
     107    11      36       42        42
     108    10      37       43        42
     109    10      37       43        41
     110     9      38       44        41
     111     9      38       44        40
     112     8      39       45        40
     113     8      39       45        39
     114     7      40       46        39
     115     7      40       46        38
     116     6      41       47        38
     117     6      41       47        37
     118     5      42       48        37
     119     5      42       48        36
     120     4      43       49        36
     121     4      43       49        35
     122     3      44       50        35
     123     3      44       50        34
     124     2      45       51        34
     125     2      45       51        33
     126     1      46       52        33
     127     1      46       52        32
     128     0      47       53        32
     129     0      47       53        31

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P653.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S653
    theorem mainRow (q r j hits bad extra : Nat)
        (paths : 56 <= hits+bad+extra) (a : hits+1 <= r)
        (b : bad <= q) (c : extra <= j) : 57 <= q+r+j := by omega
     
    theorem exceptional (s e : Nat) (x : s <= 254)
        (a : 45*e <= s-1) : e <= 5 := by omega
     
    theorem firstPacking (w s : Nat) (x : s <= 254)
        (a : 7 <= w  ->  7*41 <= s+21) : w <= 6 := by omega
     
    theorem pricing (s w h l b : Nat)
        (a : s = w+h+l) (k : 2*l + 6*h <= 2*b) :
        s + 2*h <= b+w := by omega
     
    theorem smallPack (s e w : Nat) (a : s <= 133)
        (j : e*49 <= s-1) (p : 3 <= w  ->  3*48 <= s+3) :
        e <= 2  /\  w <= 2 := by omega
     
    theorem hubs (s w h b : Nat) (a : 57 <= s) (m : b <= 127)
        (p : s+2*h <= b+w) (j : w <= 2)
        (z : w = 0  ->  s = h) (l : w = 1  ->  48 <= h) :
        w = 2  /\  h <= 37 := by omega
     
    theorem leaves (h s n : Nat) (p : s+2*h <= 129)
        (d : 95 <= s) (g : 48 <= n+h+1) : n >= 30 := by omega
     
    theorem impossible (s h n : Nat) (p : s+2*h <= 129)
        (j : 54 <= n+h+1) (x : 107+n <= s) : False := by omega
     
    theorem extraPoint (i j : Int) (hi : i != 0)
        (hz : i+j=0) : j != 0 := by omega
    #print axioms mainRow
    #print axioms exceptional
    #print axioms firstPacking
    #print axioms pricing
    #print axioms smallPack
    #print axioms hubs
    #print axioms leaves
    #print axioms impossible
    #print axioms extraPoint
    end S653

