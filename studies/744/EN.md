# A 431-copy bound retaining correction concentration

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With even tables five times the copy count plus twice the corrections is at least 2154. Concentration of corrections or contact with high endpoints adds a surcharge. Zero corrections imply at least 431 copies.

## V   Corrections and Petersen counts

At a vertex let c count nonzero corrections, t copies and r departures. By Study 689, r is at most three times t plus c, with t at least four when r is positive and c zero. Use triple copy incidences as units.

    3t + 12[c>0] + (c-4)_+ >= 12[r>0]+12[r>=22]+6[r>=22,c>0]

An uncorrected high vertex needs eight copies. At a corrected high vertex even if c exceeds four, three times t plus c reaches 22, giving at least 30 after the fixed charge. Other vertices pay the base charge.

## Conservation for the corrections

Study 689 establishes bilateral conservation for corrections themselves. Study 732 thus bounds their tail by four times the difference between d corrected tables and a distinct endpoints. With z corrected high vertices, Study 743 gives

    12(1077)+6z <= 12(s+j)+6z <= 30P+12d-8(d-a)
    3(2154)+3z+4(d-a) <= 3(5P+2d)

At zero d at least 431 copies are needed. At positive d also retain the table charge of Study 740 and use the stronger bound.

## Scope of verification

Lean proves local charges, the concentration adjustment and rounding.

Enumerate minimum charges with and without the high-degree constraint and retain the high-degree premium.

## Minimum local expenditure by correction degree

Enumerate minimum charges with and without the high-degree constraint and retain the high-degree premium.

       c   basic    high    high minus 24
       0      12      24           0
       1      12      33           9
       2      12      33           9
       3      12      33           9
       4      12      30           6
       5      13      31           7
       6      14      32           8
       7      15      30           6
       8      16      31           7
       9      17      32           8
      10      18      30           6
      11      19      31           7
      12      20      32           8
      13      21      30           6
      14      22      31           7
      15      23      32           8
      16      24      30           6
      17      25      31           7
      18      26      32           8
      19      27      30           6
      20      28      31           7
      21      29      32           8
      22      30      30           6
      23      31      31           7
      24      32      32           8
      25      33      33           9
      26      34      34          10
      27      35      35          11
      28      36      36          12
      29      37      37          13
      30      38      38          14
      31      39      39          15

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P744.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S744
    theorem price (c r t : Nat) (u : r <= 3*t+c) (a : 0 < r  ->  c=0  ->  4 <= t) :
        (if 0 < r then 12 else 0)+(if 22 <= r then 12 else 0)+
        (if 22 <= r  /\  0 < c then 6 else 0) <=
        3*t+(if 0 < c then 12 else 0)+(c-4) := by
      repeat' first | split | omega
    theorem total (s j z P d a L : Nat) (h : 1077 <= s+j)
        (e : a <= d) (u : L <= 4*(d-a))
        (p : 12*(s+j)+6*z <= 30*P+12*a+L) :
        3*2154+3*z+4*(d-a) <= 3*(5*P+2*d)  /\  2154 <= 5*P+2*d  /\ 
        (d=0  ->  431 <= P) := by omega
    #print axioms price
    #print axioms total
    end S744

