# Endpoint-limited swap corrections and a stable copy bound

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 Moore graph of diameter two define the correction on each nonedge as the separated transposition total minus the even count. Suppose all corrections are even and the nonzero corrections have a distinct endpoints in total. A piecewise linear lower bound survives arbitrary partial cancellation of copy multiplicities.

## 1   Statement and units

Let P count unlabelled Petersen copies and use a plus subscript for positive part. Our claim is

    10P >= min {18(57-a)_+, 16(61-a)_+}

For example the floors are 98 at zero endpoints, 82 at ten, 31 at forty and two at 56. We count distinct endpoints. Tables may share them and correction magnitudes need not be small.

Write p for pair multiplicity, T for swap total and e for even count. The transport count of Study 443 with the revision in Study 621 gives

    delta = T-e         p+T = 1540        p+delta = 1540-e

With even corrections an odd multiplicity gives 102 copies directly by Study 650, exceeding the largest required bound here. It remains to treat even p.

## 2   Why the support is enlarged

Let V be the copy union, D the correction endpoints and S their union of size s. We retain endpoints even if a correction cancels p exactly. Put C equal to V outside D and write c for its size. Then

    s = a+c        s >= 57

The second assertion follows from Study 639 since every endpoint of a deviation of e from 1540 belongs to S. Enlargement reduces the available exterior reference points while keeping every copy vertex and its centers inside.

## 3   An uncorrected row suffices

Fix v in C. Write R for its remote points in copies, r for their number and q(x) for the host degree into S. The entire correction row at v vanishes, so the commuting matrix Q of Study 645 has nonedge support exactly R in this row. All exterior nonedge rows vanish. Other rows within S may have arbitrary corrections.

Only the path endpoints use these support facts. Thus for r at most 54 we may still mark directions with q at least 57 minus r. Since q(v) is at least four, their number E satisfies

    E(56-r) <= s-5

For u in R there are at least two other partners in its branch and at least three neighbors in R. These facts depend only on even copy multiplicities. The pentagon count of Study 646 yields

    q(u) >= 63-r-E

## 4   Rechecking the second moment

For each y in S other than v count its neighbors in R. Their total is at least r times the previous floor, and the second factorial moment at most r times r minus four. Given a cap L on s, define the integer b below. Every nonnegative integer k satisfies

    b = 63-r-floor((L-5)/(56-r))
    2k r b <= r(r-4) + (L-1) k(k+1)

Both certificates of Study 646 apply unchanged. Through size 60 every point of C occurs at least 18 times. Through 122 it occurs at least 16 times. Beyond this Study 642 still gives eight because C lies in the copy union.

## 5   Eliminating the unknown size

It suffices to count incidences at C. The three ranges give the following conservative prices.

    18(57-a)_+        16(61-a)_+        8(123-a)_+

The third price is at least the smaller of the first two. Their crossing is at 25, with the first price smaller for larger a. This gives the stated formula. Each known point in the intersection of D and V would add at least eight incidences. We do not assume such overlap.

## 6   Verification boundary

Lean checks support accounting, the exception budget and elimination of size. The program recalculates all 80 moment gaps and minimizes over sizes for 57 endpoint counts. The local use of commutation and the covering argument are proved here.

## Prices by correction endpoints

The three ranges give minimum incidence prices and a copy floor.

      a   short   middle     long  floor P
      0   1026     976      984       98
      1   1008     960      976       96
      2    990     944      968       95
      3    972     928      960       93
      4    954     912      952       92
      5    936     896      944       90
      6    918     880      936       88
      7    900     864      928       87
      8    882     848      920       85
      9    864     832      912       84
     10    846     816      904       82
     11    828     800      896       80
     12    810     784      888       79
     13    792     768      880       77
     14    774     752      872       76
     15    756     736      864       74
     16    738     720      856       72
     17    720     704      848       71
     18    702     688      840       69
     19    684     672      832       68
     20    666     656      824       66
     21    648     640      816       64
     22    630     624      808       63
     23    612     608      800       61
     24    594     592      792       60
     25    576     576      784       58
     26    558     560      776       56
     27    540     544      768       54
     28    522     528      760       53
     29    504     512      752       51
     30    486     496      744       49
     31    468     480      736       47
     32    450     464      728       45
     33    432     448      720       44
     34    414     432      712       42
     35    396     416      704       40
     36    378     400      696       38
     37    360     384      688       36
     38    342     368      680       35
     39    324     352      672       33
     40    306     336      664       31
     41    288     320      656       29
     42    270     304      648       27
     43    252     288      640       26
     44    234     272      632       24
     45    216     256      624       22
     46    198     240      616       20
     47    180     224      608       18
     48    162     208      600       17
     49    144     192      592       15
     50    126     176      584       13
     51    108     160      576       11
     52     90     144      568        9
     53     72     128      560        8
     54     54     112      552        6
     55     36      96      544        4
     56     18      80      536        2

## Selected extended-support certificates

All 80 cases are rerun. Selected rows shown.

       L    r    E     b     k      gap
      60    6    1    56     5     1578
      60   10    1    52     8     4012
      60   14    1    48    11     6856
      60   18    1    44    13     9602
      60   22    1    40    14    11854
      60   26    1    36    15    13348
      60   30    2    31    15    12960
      60   34    2    27    15    12360
      60   38    3    22    14     9726
      60   42    3    18    12     7344
      60   46    5    12     9     2694
      60   48    6     9     7      632
     122    6    2    55     2      582
     122   10    2    51     4     1600
     122   14    2    47     5     2810
     122   18    3    42     6     3738
     122   22    3    38     6     4554
     122   26    3    34     7     5028
     122   30    4    29     7     4624
     122   34    5    24     6     3690
     122   38    6    19     5     2298
     122   42    8    13     4      352

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P654.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S654
    theorem unions (s a t c : Nat) (h : s <= a+t)
        (j : s <= a+c) : s-a <= c  /\  s-a <= t := by omega
     
    theorem high (a p s c : Nat)
        (x : 123 <= s) (j : s <= a+c) (l : 8*c <= 10*p) :
        984 <= 10*p+8*a := by omega
     
    theorem applyPrice (s a t p : Nat) (low : 57 <= s)
        (coverage : s <= a+t)
        (first : s <= 60  ->  18*t <= 10*p)
        (second : s <= 122  ->  16*t <= 10*p)
        (third : 8*t <= 10*p) :
        10*p+16*a >= 976  \/  10*p+18*a >= 1026 := by omega
     
    theorem robust (s a t p : Nat) (low : 57 <= s)
        (coverage : s <= a+t)
        (first : s <= 60  ->  18*t <= 10*p)
        (second : s <= 122  ->  16*t <= 10*p)
        (third : 8*t <= 10*p) :
        10*p >= min (18*(57-a)) (16*(61-a)) := by omega
     
    theorem positive (p a : Nat) (h : a <= 56)
        (j : 10*p >= min (18*(57-a)) (16*(61-a))) :
        p >= 2 := by omega
     
    theorem exceptional (q s e r : Nat)
        (a : 4 <= q) (b : e*(56-r)+1+q <= s) :
        e*(56-r)+5 <= s := by omega
     
    theorem combine (p a : Nat)
        (h : 102 <= p  \/  10*p >= min (18*(57-a)) (16*(61-a))) :
        10*p >= min (18*(57-a)) (16*(61-a)) := by omega
    #print axioms unions
    #print axioms high
    #print axioms applyPrice
    #print axioms robust
    #print axioms positive
    #print axioms exceptional
    #print axioms combine
    end S654

