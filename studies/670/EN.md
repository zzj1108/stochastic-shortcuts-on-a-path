# Characteristic polynomials modulo two and the root-four obstruction

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At an absolute edge ratio of 186 the integer cost in Study 669 can be small. Reducing the characteristic polynomial modulo two constrains the total zero multiplicity available to both kernel components. Combined with a real square trace it gives rank at least 904 and hence a uniform rank bound over edge ratios.

## 1   A signing-independent zero capacity

Host adjacency A satisfies A squared equal to 56 times the identity minus A plus the all-ones matrix. On the orthogonal complement of constants only 7 and negative 8 occur. Including 57 on constants, dimension and vanishing trace give the multiplicities.

    chi_A(t)=(t-57)(t-7)^1729(t+8)^1520

A real symmetric signing G reduces to A modulo two. Since the determinant is an integral polynomial, characteristic polynomial formation commutes with reduction. Hence

    chi_G(t) mod 2 = t^1520 (t+1)^1730

These are algebraic multiplicities. No diagonalization over the binary field or identification of binary rank with real rank is needed.

## 2   Two kernel components compete for capacity

After global sign reversal if necessary take h equal to 186. The integer root and irreducible cubic quotient of Study 668 give

    p_186(t)=(t-4)(t^3+4t^2-153t-798)

The cubic reduces to t times the square of t plus one. If m is the integer multiplicity and k the common cubic multiplicity, these monic factors to their respective powers divide the integral characteristic polynomial. The quotient remains monic and cannot cancel any reduced zero roots.

    m+k <= 1520       2k <= 1730       L=m+3k

## 3   Coupling to a real trace

In Study 669 take u(t) equal to twice t squared plus thirteen t minus 36. Substitution in the integer, cubic and total trace formulas yields

    2304m+217762k <= 92576250

Double this inequality and add 210850 times the first capacity bound. The left side is exactly 215458 times L. Thus L is at most 2346 and rank at least 904. The accounting boundary is attained by m equal to 1107 and k equal to 413. This is feasibility only for the numerical constraints.

## 4   Synthesis and verification

By Studies 667 to 669 a symmetric signing at any actual edge ratio h gives rank at least 904 for Q minus hG, improving to 1227 if four divides h. A skew signing at zero h gives at least 1426.

Lean verifies the host multiplicity arithmetic, square trace, elimination and boundary example. The program independently fixes cubic multiplicity and rank. Monic divisibility and reduction justify applying both budgets to the same multiplicities.

## Integral scan around the crossover

Maximize the integer multiplicity at each cubic multiplicity. Slack uses the square budget.

       k      m     m+k    null   rank        slack
     401   1119    1520    2322    928      2675512
     402   1118    1520    2324    926      2460054
     403   1117    1520    2326    924      2244596
     404   1116    1520    2328    922      2029138
     405   1115    1520    2330    920      1813680
     406   1114    1520    2332    918      1598222
     407   1113    1520    2334    916      1382764
     408   1112    1520    2336    914      1167306
     409   1111    1520    2338    912       951848
     410   1110    1520    2340    910       736390
     411   1109    1520    2342    908       520932
     412   1108    1520    2344    906       305474
     413   1107    1520    2346    904        90016
     414   1051    1465    2293    957         1278
     415    957    1372    2202   1048           92
     416    862    1278    2110   1140         1210
     417    768    1185    2019   1231           24
     418    673    1091    1927   1323         1142
     419    578     997    1835   1415         2260
     420    484     904    1744   1506         1074
     421    389     810    1652   1598         2192
     422    295     717    1561   1689         1006
     423    200     623    1469   1781         2124
     424    106     530    1378   1872          938
     425     11     436    1286   1964         2056

## Cost inferred from rank

Use the fewest cubic packets allowed by reduction modulo two at a fixed rank.

    rank  min k      m         cost        slack
     894    418   1102     93563524      -987274
     895    418   1101     93561220      -984970
     896    417   1103     93348066      -771816
     897    417   1102     93345762      -769512
     898    416   1104     93132608      -556358
     899    416   1103     93130304      -554054
     900    415   1105     92917150      -340900
     901    415   1104     92914846      -338596
     902    414   1106     92701692      -125442
     903    414   1105     92699388      -123138
     904    413   1107     92486234        90016
     905    413   1106     92483930        92320
     906    412   1108     92270776       305474
     907    412   1107     92268472       307778
     908    411   1109     92055318       520932
     909    411   1108     92053014       523236
     910    410   1110     91839860       736390
     911    410   1109     91837556       738694
     912    409   1111     91624402       951848

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P670.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S670
    def total (a b c : Int) := 3250*a*a + 185250*(b*b+2*a*c) + 20933250*c*c
    def root (r a b c : Int) := (a+b*r+c*r*r)^2
    def cubic (r h a b c : Int) :=
      4*a*a + 338*(b*b+2*a*c) + 6*h*b*c + 44354*c*c - root r a b c
    theorem multiplicities (i j : Nat) (count : i+j=3249)
        (tr : 57+7*i=8*j) : i=1729  /\  j=1520 := by omega
    theorem reduction : 153%2=1  /\  798%2=0  /\  4%2=0 := by decide
    theorem cost : total (-36) 13 2 = 92576250  /\ 
        root 4 (-36) 13 2 = 2304  /\  cubic 4 186 (-36) 13 2 = 217762 := by decide
    theorem elimination (m k : Nat) (par : m+k <= 1520)
        (h : 2304*m+217762*k <= 92576250) :
        215458*(m+3*k) <= 2*92576250+210850*1520 := by omega
    theorem rank (m k r : Nat) (dim : m+3*k+r=3250)
        (par : m+k <= 1520) (tr : 2304*m+217762*k <= 92576250) :
        904 <= r := by
      have z := elimination m k par tr
      omega
    theorem witness :
        1107+413=1520  /\  1107+3*413+904=3250  /\ 
        2304*1107+217762*413 <= 92576250 := by decide
    #print axioms multiplicities
    #print axioms reduction
    #print axioms cost
    #print axioms elimination
    #print axioms rank
    #print axioms witness
    end S670

