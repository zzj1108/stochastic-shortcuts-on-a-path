# Replacing per-edge charges by correction degree tails

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the even branch let s count deviation endpoints and j those with exceptional degree at least 22. Four times their sum is at most ten times the copy count plus four times the number of corrected tables. The coefficient on corrections was eight in Study 679. We apply conservation slack a second time to the corrections themselves.

## 1   Two different supports

On a table write e for the even-transport count and p for the Petersen multiplicity through its nonedge. Denote the correction by delta. By Study 680

    delta=1540-e-p

Write r(v) for incident deviations from 1540, c(v) for incident nonzero corrections and u(v) for copies containing v. The two sets can cancel. Globally let d count corrected tables, a their distinct endpoints and P all copies.

## 2   Conservation of the correction

On a host edge xy sum p(xz) over other neighbors z of y. A counted copy contains x,z and hence their unique common neighbor y. The sum is exactly twice the number of copies through xy and is unchanged by reversal.

The deviation term has the same conservation by Study 666. Their difference delta inherits it. Study 686 uses bilateral sums of nonzero weights with no sign requirement, giving

    a <= d         sum_v max(c(v)-4,0) <= 6(d-a)

## 3   A local allocation

When r is positive and c zero, the intersection closure of Study 679 forces u at least four. Each uncorrected deviation also needs at least two copies, so r is at most three times u plus c. Scale by three to avoid fractions and set

    price(c)=12 [c>0]+2 max(c-4,0)

The sum of three times u and the price is at least 12 at active vertices and at least 24 if r is at least 22. With c zero, u is at least eight. For c from one to four it is at least six. Above four use three times u at least 22 minus c to obtain at least 26 plus c.

## 4   Aggregate cost

Sum over vertices. Each copy counts at ten vertices. The total price is at most twelve times a plus twelve times the difference d minus a, hence twelve times d. Divide by three to obtain

    4(s+j) <= 10P+4d

Concentrated corrections increase the tail. Dispersed corrections use more endpoints, whose number is limited by conservation. The two costs use complementary portions of d. Lean checks the local and aggregate costs and the program tabulates margins by correction degree.

## High-degree costs scaled by three

At each correction degree take the smallest copy multiplicity compatible with degree 22.

       c   price  min u    total    slack
       0       0      8       24        0
       1      12      7       33        9
       2      12      7       33        9
       3      12      7       33        9
       4      12      6       30        6
       5      14      6       32        8
       6      16      6       34       10
       7      18      5       33        9
       8      20      5       35       11
       9      22      5       37       13
      10      24      4       36       12
      11      26      4       38       14
      12      28      4       40       16
      13      30      3       39       15
      14      32      3       41       17
      15      34      3       43       19
      16      36      2       42       18
      17      38      2       44       20
      18      40      2       46       22
      19      42      1       45       21
      20      44      1       47       23
      21      46      1       49       25
      22      48      0       48       24

## Endpoints versus appearances

Compare the conserved bound with charging each endpoint appearance.

       d      a     bound       old
       1      1        12        24
       2      2        24        48
       3      3        36        72
       4      4        48        96
       5      5        60       120
       6      6        72       144
       7      7        84       168
       8      8        96       192
       9      9       108       216
      10     10       120       240
      11     11       132       264
      12     12       144       288
      13     13       156       312
      14     14       168       336
      15     15       180       360
      16     16       192       384
      17     17       204       408
      18     18       216       432
      19     19       228       456
      20     20       240       480

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P689.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S689
    def price (c : Nat) := (if c = 0 then 0 else 12) + 2*(c-4)
    theorem basic (u c : Nat) (clean : c=0  ->  4 <= u) :
        12 <= 3*u + price c := by
      unfold price
      split <;> omega
    theorem high (r u c : Nat) (charge : r <= 3*u+c)
        (rich : 22 <= r) : 24 <= 3*u+price c := by
      unfold price
      split <;> omega
    theorem total (a d surplus : Nat)
        (s : a <= d) (pay : surplus <= 6*(d-a)) :
        12*a+2*surplus <= 12*d := by omega
    theorem sumCost (s j P d a surplus : Nat)
        (h : 12*(s+j) <= 30*P+12*a+2*surplus)
        (e : a <= d) (q : surplus <= 6*(d-a)) :
        4*(s+j) <= 10*P+4*d := by
      have r := total a d surplus e q
      omega
    #print axioms basic
    #print axioms high
    #print axioms total
    #print axioms sumCost
    end S689

