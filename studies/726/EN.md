# A linear certificate and spectral correction on large supports

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With zero directions and at least 760 active vertices, there are at least 1858 odd tables. This uses both a local contact cap on 58 points and the internal edges of the entire support.

## III   Supports and weights with zero directions

Suppose B is at most 1857. Every active point has degree at least two, hence u at most 1857. Take S from Study 722. Write T for host arcs from S to U and M for arcs inside U. Sum the prices of Study 725 in their two regions.

    59(3248+2u)+112(u-58) <= 118B+57T+2M

Use j equal to two in the integer tangent of Study 723. Centre the indicator of U and use seven as the largest eigenvalue on the orthogonal complement of constants. Thus

    2T <= 1653+3u      65M <= 455u+u^2

After substitution the required cost increases on this interval. Bound the difference of squares from 760 by 2617 times the increment, since u plus 760 is at most 2617. Even the lower endpoint forces twice B above 3719.

We retain the slightly weaker 1858 for combination with shorter supports.

## Scope of verification

Lean checks the integer contradiction from the two moments and aggregate prices.

Test all 1098 possible support lengths under the contrary assumption and display spaced samples.

## Budget curve at large support

Test all 1098 possible support lengths under the contrary assumption and display spaced samples.

       u     max T      max M   min B
     760      1966      14206    1860
     800      2026      15446    1888
     840      2086      16735    1915
     880      2146      18073    1942
     920      2206      19461    1967
     960      2266      20898    1992
    1000      2326      22384    2016
    1040      2386      23920    2039
    1080      2446      25504    2061
    1120      2506      27138    2082
    1160      2566      28821    2102
    1200      2626      30553    2122
    1240      2686      32335    2141
    1280      2746      34166    2159
    1320      2806      36046    2176
    1360      2866      37975    2192
    1400      2926      39953    2208
    1440      2986      41981    2222
    1480      3046      44058    2236
    1520      3106      46184    2249
    1560      3166      48360    2261
    1600      3226      50584    2272
    1640      3286      52858    2283
    1680      3346      55181    2292
    1720      3406      57553    2301
    1760      3466      59975    2309
    1800      3526      62446    2316
    1840      3586      64966    2323
    1857      3612      66052    2325

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P726.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S726
    theorem long (u T M B : Nat) (lo : 760 <= u) (hi : u <= B)
        (a : 59*(3248+2*u)+112*(u-58) <= 118*B+57*T+2*M)
        (b : 2*T <= 1653+3*u) (c : 65*M <= 455*u+u*u) :
        1860 <= B := by
      by_cases x : B < 1860
      * have v := Nat.mul_le_mul_right (u-760) (show u+760 <= 2619 by omega)
        have w := Nat.mul_le_mul_left u lo
        rw [Nat.add_mul, Nat.mul_sub] at v
        omega
      * omega
    #print axioms long
    end S726

