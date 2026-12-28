# Odd-table support and omitted vertex charges under even angle degrees

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Allow odd corrections but require even degrees in each center's graph of odd corrections. Suppose at least one separated table has an odd number of even transports. If z distinct vertices occur as endpoints of odd corrections, P plus z is at least 102. We omit these vertices from copy charges while retaining full support for adjacency projections.

## 1   Roles of the two supports

Let H record even counts modulo two, Z Petersen multiplicities modulo two and R their sum. The host is a hypothetical degree-57 Moore graph of diameter two with adjacency A. Assume zero direction matrix D for R and nonzero H. Use U of size u for the active set of H and E of size z for the endpoints of R.

Study 655 gives the exchange equation below. Zero D also gives even H degrees inside every neighborhood. The projection, twin and position proofs of Studies 647 and 648 apply to H. They use only the equation, even row weights, branch parity and nonedge support.

    H = AH + HA        u >= 102        k(58-k)+1 <= u

Here k is an active column weight. Only on U outside E do we identify the column with the actual copy column and use k at most six times t. Suppose P plus z is at most 101. Each retained active point occurs in some copy, so

    u <= 10P + z <= 1010

## 2   Keeping the forest at small support

If u is at most 216, retained weights are two or at least 56. In the latter case throughout, each vertex costs ten, giving P plus z at least 102. A light column forces u at least 115. Take W to be the union of supports of retained light columns only. Its members have at least 56 neighbors in the full U.

By Study 649, W has at most four members with two of degree at most one inside W. Each sees at most three retained light neighbors by the injection into pairs of the other members. The union of their internal neighborhoods after removing these light points has size at least 105. Only now remove E, losing at most z points once.

For h retained heavy columns this yields the first line. From 217 through 259 the light ceiling is four, the heavy floor is 54 and internal degree at least 54 gives the second line when light columns exist.

    h+z >= 105       10P >= 4(u-z) + 6h       P+z >= 109
    h+z >= 101       10P >= 4(u-z) + 5h       P+z >= 138

With only heavy columns in the second range each costs nine, also sufficient. From 260 through 312 every retained active point costs at least four, giving P plus z at least 104.

## 3   Repricing large supports

For u at least 313 redefine W as the union of H supports of retained active points with t at most three. Members have degree at least 40 into U, increasing to 52 through u equal to 374. The packing test of Study 650 acts on the full U, giving

    w <= 7   (313 <= u <= 374)       w <= 69   (375 <= u <= 1010)

Charge twelve units only to points of U outside both E and W and divide evenly over their copies. Each priced point of low multiplicity still forces at least eight minus twice t members of W in each incident copy, because its entire column is unchanged. Those members may also lie in E and were already unpriced.

Two priced singletons in a copy still must be adjacent. The load limit of 36 per copy is unchanged. Consequently

    12(u-z-w) <= 36P        3P+z >= 306

This contradicts the assumption and completes the case analysis.

## 4   Applications and limits

If exactly four corrections are odd, Study 655 places them on a quadrangle at one center and z equals four. With an odd table this yields P at least 98. Six odd corrections with zero directions have z at most six, giving 96. An odd table here refers to odd e, distinct from an odd correction.

If H vanishes, Section 1 has no active column to project. The real commutation method must then account for even corrections as well.

## 5   Checks

Lean checks the adjusted budgets. The program runs all combinations of exclusion counts from zero through 102 and support sizes from 102 through 1010, and checks copy prices. The geometric hypotheses needed for transfer are detailed above.

## Bounds after excluding priced vertices

The last column adds excluded points. Large supports start at 313.

       z   floor    large     total
       0     102      102       102
       3      99      101       102
       6      96      100       102
       9      93       99       102
      12      90       98       102
      15      87       97       102
      18      84       96       102
      21      81       95       102
      24      78       94       102
      27      75       93       102
      30      72       92       102
      33      69       91       102
      36      66       90       102
      39      63       89       102
      42      60       88       102
      45      57       87       102
      48      54       86       102
      51      51       85       102
      54      48       84       102
      57      45       83       102
      60      42       82       102
      63      39       81       102
      66      36       80       102
      69      33       79       102
      72      30       78       102
      75      27       77       102
      78      24       76       102
      81      21       75       102
      84      18       74       102
      87      15       73       102
      90      12       72       102
      93       9       71       102
      96       6       70       102
      99       3       69       102
     102       0       68       102

## High-load copies

Excluded vertices can occupy spare positions.

      a   b   c   d  spare  load
      0   0   0  10      0    30
      0   0   5   3      2    29
      0   0   6   2      2    30
      0   0   7   1      2    31
      0   0   8   0      2    32
      0   3   2   1      4    29
      0   3   3   0      4    30
      0   4   0   2      4    30
      0   4   1   1      4    31
      0   4   2   0      4    32
      0   5   0   0      5    30
      0   5   0   1      4    33
      0   5   1   0      4    34
      0   6   0   0      4    36
      1   3   0   0      6    30
      2   0   0   2      6    30
      2   0   1   1      6    31
      2   0   2   0      6    32
      2   1   0   0      7    30
      2   1   0   1      6    33
      2   1   1   0      6    34
      2   2   0   0      6    36

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P656.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S656
    theorem transfer (p z u : Nat) (tot : u <= 10*p+z)
        (h : p+z <= 101) : u <= 1010 := by omega
     
    theorem heavy (p z u : Nat) (h : u >= 102)
        (b : 10*(u-z) <= 10*p) : 102 <= p+z := by omega
     
    theorem forestA (p z u h : Nat) (a : u >= 115)
        (b : 105 <= h+z)
        (c : 4*(u-z)+6*h <= 10*p) : 109 <= p+z := by omega
     
    theorem forestB (p z u h : Nat) (a : u >= 217)
        (b : 101 <= h+z)
        (c : 4*(u-z)+5*h <= 10*p) : 138 <= p+z := by omega
     
    theorem lowerMid (p z u : Nat) (a : u >= 260)
        (b : 4*(u-z) <= 10*p) : 104 <= p+z := by omega
     
    theorem large (p z u w : Nat) (h : u >= 313)
        (j : u <= 374  ->  w <= 7) (k : w <= 69)
        (c : 12*(u-z-w) <= 36*p) :
        306 <= 3*p+z := by omega
     
    theorem total (p z u : Nat) (h : p+z <= 101)
        (small : u <= 259  ->  p+z >= 102)
        (mid : 260 <= u  ->  u <= 312  ->  p+z >= 104)
        (big : 313 <= u  ->  3*p+z >= 306) : False := by omega
    #print axioms transfer
    #print axioms heavy
    #print axioms forestA
    #print axioms forestB
    #print axioms lowerMid
    #print axioms large
    #print axioms total
    end S656

