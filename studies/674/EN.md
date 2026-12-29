# At least 1066 deviations from 1540 in the even branch

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree 57 diameter two Moore graph suppose every separated table has an even number of even transports. At least 1066 tables then differ from 1540. Moreover, for P induced Petersen copies and d nonzero exchange corrections, fifteen times P plus d is at least 1066 in this branch.

## 1   Exceptional pairs and two distinct vertex sets

At each nonedge let e count even permutations among 3080 separated choices. Let b count nonedges with e different from 1540 and suppose b at most 1065. By conservation in Study 666 the exceptional endpoints number s at most b. Delete them and peel by Study 671. This leaves a connected good core E of minimum degree at least 13 with complement size t at most s plus 73.

Use the signing G of Study 638 with Gram matrix Z. Study 672 gives an actual internal edge ratio h such that the E principal block of R vanishes.

    Q=Z^2-169Z+3192I       R=Q-hG

## 2   Incompatible rank bounds

If G is skew then h is zero and Study 667 gives rank at least 1426. For symmetric G, Study 673 excludes two modulo four and Study 668 guarantees evenness. The classification in Studies 667 to 670 now gives at least 1227. Take the smaller bound.

By Study 672 each nonzero boundary row in the complement requires at least thirteen exceptional partners. After reserving one incidence for every endpoint, such a row costs twelve more. With r the rank this gives

    12r+s <= 12t+2b       12r <= 11s+876+2b <= 13b+876
    13(1065)+876=14721 < 14724=12(1227)

This is a strict contradiction. The uniform rank bound of 904 would not suffice. Local pentagon parity supplies the independent information excluding root four.

## 3   Halving the coefficient in copy counting

Let p be the number of copies through a nonedge, T the total transpositions in its separated transports and the correction be T minus e. Studies 443 and 621 give

    p + (T-e)=1540-e          sum p=30P

At every exceptional position without correction, p is positive even and at least two. The other positions cost at most d and may be fully charged even if the correction cancels p. Thus

    1066 <= b <= 15P+d

Equality throughout forces every corrected position to be exceptional with p zero, and every occupied nonedge to carry exactly two copies. All corrections must then be even.

## 4   Dependencies and replay

Lean certifies final rank elimination and the copy budget. The program scans all b and s jointly for ratio exclusion and the integral rank ceiling. Matrix, spectral and graph arguments depend on the proofs cited above. Per-table balance is unnecessary, but every e must be even.

## Rank gaps for both signings

Enumerate endpoint sizes and retain the largest rank ceiling for each budget.

        b    cap    sym    skew
     1050   1210     17     216
     1051   1211     16     215
     1052   1212     15     214
     1053   1213     14     213
     1054   1214     13     212
     1055   1215     12     211
     1056   1217     10     209
     1057   1218      9     208
     1058   1219      8     207
     1059   1220      7     206
     1060   1221      6     205
     1061   1222      5     204
     1062   1223      4     203
     1063   1224      3     202
     1064   1225      2     201
     1065   1226      1     200

## Copy bounds in the even branch

The last column bounds odd corrections at the displayed minimum copy count only.

        d   min P     slack     max m
        0      72        14         0
        1      71         0         1
        2      71         1         2
        3      71         2         3
        4      71         3         4
        7      71         6         7
        8      71         7         8
       12      71        11        12
       24      70         8        24
       36      69         5        36
       60      68        14        60
      120      64        14       120
      240      56        14       240
      480      40        14       480
      720      24        14       720
      900      12        14       360
     1050       2        14        60
     1065       1        14        30
     1066       0         0         0

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P674.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S674
    theorem rankCeiling (s t b r : Nat)
        (inc : s <= b) (core : t <= s+73)
        (cross : 12*r+s <= 12*t+2*b) :
        12*r <= 11*s+876+2*b  /\  12*r <= 13*b+876 := by omega
    theorem gap (s t b r : Nat) (inc : s <= b) (cap : b <= 1065)
        (core : t <= s+73) (cross : 12*r+s <= 12*t+2*b)
        (spectrum : 1227 <= r) : False := by
      have h := rankCeiling s t b r inc core cross
      omega
    theorem conditional (P m d b : Nat) (cover : 2*b <= 30*P+2*d)
        (floorB : 1066 <= b) (odd : m <= d) (unit : m <= 30*P) :
        1066 <= 15*P+d  /\  m <= min d (30*P) := by omega
    theorem tight (P d b : Nat) (cover : 2*b <= 30*P+2*d)
        (floorB : 1066 <= b) (cap : 15*P+d=1066) :
        b=1066  /\  2*b=30*P+2*d := by omega
    #print axioms rankCeiling
    #print axioms gap
    #print axioms conditional
    #print axioms tight
    end S674

