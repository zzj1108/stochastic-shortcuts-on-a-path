# An edge budget reserving host neighbours

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

An edge of the odd-table graph obeys a four-parameter bound combining exterior charges with neighbours unavailable to the readings.

## II   Adaptive covers of odd tables

Let xy be an odd edge of degrees k and l at most 28. Root at x with q host neighbours in the active set U and direction degree d under symmetric D. Write B for total odd edges. For each of the 57 neighbours z inspect the AH row and denote its input weight by c_z.

Every nonneighbour occurs once, host neighbours never occur and the root occurs 57 times. This gives an exact identity, with K the H degree sum over host neighbours of the root.

    2B = K + sum_z c_z - 56k

Zero rows cost at least twice k. Coordinate y permits at most l minus one such row, leaving at least 58 minus l nonzero rows. Each costs 58 by kernel distance. At least the positive part of 58 minus l minus q are exterior. By Study 713,

    2B >= 58k+(58-l)(58-2k)+K+(58-l-q)_+ (k-d)

Here K is at least twice q and d at most q. The two supplements account respectively for unused neighbours and participating exterior rows that must pay more.

## Scope of verification

Lean verifies root subtraction and the arithmetic transition from grouped costs.

At partner degree 28 find the cheapest interior count for each root degree.

## Reserved neighbours and exterior charges

At partner degree 28 find the cheapest interior count for each root degree.

     k     old sum   min total   first q   last q
     2        1736        1740         2        2
     4        1732        1740         4        4
     6        1728        1740         6        6
     8        1724        1740         8        8
    10        1720        1740        10       10
    12        1716        1740        12       12
    14        1712        1740        14       14
    16        1708        1740        16       16
    18        1704        1740        18       18
    20        1700        1740        20       20
    22        1696        1740        22       22
    24        1692        1740        24       24
    26        1688        1740        26       26
    28        1684        1740        28       28

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P714.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S714
    theorem budget (B k l q d K c a u : Nat) (tot : 2*B+56*k=K+c)
        (h : 114*k+a*(58-2*k)+u*(k-d) <= c)
        (p : 58-l <= a) (r : 58-l-q <= u) :
        58*k+(58-l)*(58-2*k)+K+(58-l-q)*(k-d) <= 2*B := by
      have x := Nat.mul_le_mul_right (58-2*k) p
      have y := Nat.mul_le_mul_right (k-d) r
      omega
    #print axioms budget
    end S714

