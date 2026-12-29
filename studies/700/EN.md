# An 822 bound, exchange balance and the obstruction to zero Petersen copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical degree-57 diameter-two Moore graph let P count Petersen copies and d count separated tables with nonzero exchange correction. Thirty times P plus d is at least 822. With all corrections zero there are at least 116 copies. We distinguish the hypotheses and examine correction sizes required for equality and for zero copies.

## 1   Table accounting and two parities

The host has parameters (3250,57,0,1). Each unordered nonedge has a table. Let e count even transports among 3080 separated choices, T all transpositions in their cycle decompositions, and p induced Petersen vertex sets containing this pair. Use the double counts of Study 443 and revised Study 621.

    delta=T-e        e+p+delta=1540        sum p=30P

Write b for departures of e from 1540, B for odd e, d for nonzero corrections and m for odd corrections. Retain Study 680's nonnegative loss L, summing p plus the nonzero correction indicator minus the departure indicator.

    b+L=30P+d       B <= b       B <= 30P+m

## 2   Even tables and positive odd support

For zero B, Studies 681 through 688 use signed matrices, departure support and spectral estimates to obtain b at least 2058. An uncorrected departure needs two copies. An odd correction needs at least one whether or not there is a departure. Endpoint charges and peeling in Studies 689 and 690 give the additional bound.

    B=0  ==>  30P+2d >= 4116+m       5P+2d >= 2084

For positive B, Studies 691 through 695 use row cancellation costs, a 28-vertex cover and even rounding to obtain B at least 822. With zero directions, Studies 696 through 699 also give P plus m at least 116. In particular if m is at most four, Study 660 gives symmetric directions of even degree with at most four edges. Any nonempty such graph contains a cycle, impossible at girth five.

    B>0  ==>  30P+m >= 822       m <= 4  ==>  P+m >= 116  (B>0)

When d is zero so is m. The first branch forces 417 copies and the second 116, giving 116 uniformly. Knowing only that m is zero leaves d in the first bound.

## 3   The global bound and equality structure

Combining the branches while retaining loss gives

    30P+d >= 822+L        b >= 822

If thirty times P plus d equals 822 only positive B is possible. Equality throughout forces both B and b to equal 822, L zero and m equal to d. Thus P is at most 27 and m at least 12. Since local losses are nonnegative each departure uses exactly one copy occurrence or one correction and all other tables use neither.

In particular distinct copies share no nonedge. Three shared vertices contain a nonadjacent pair, so copies share at most an edge. If directions vanish at equality, substitution into P plus m at least 116 gives 29P at most 706, hence P at most 24.

## 4   What zero copies would require

At P zero every p vanishes, so B equals m and b equals d. Necessary alternatives are

    m >= 822       or       m=0 and d >= 2058

Thus d at most 821 suffices for positivity. A broader sufficient condition is m at most 821 together with d at most 2057. Neither large-correction regime has been excluded. Unconditional positivity and existence of the host remain unresolved here.

## 5   Verification boundary

Lean reuses the list accounting of Study 680 and checks combination, positivity implications and equality constraints under explicit branch inputs. The collected replay links further numerical steps. Construction of transports, spectral rank and covering hypotheses from the host still require textual review. Tables use this study alone. In specific ranges one may also apply stronger estimates from Study 660.

## Only a bound on corrected tables

Take the least favourable odd count in each branch and then the smaller floor. Only this study is used.

        d  max m    binary     even   uniform
        0      0       116      417       116
        1      0       116      417       116
        2      2       114      416       114
        3      2       114      416       114
        4      4       112      416       112
        5      4       112      415       112
        6      6        28      415        28
        7      6        28      414        28
        8      8        28      414        28
       10     10        28      413        28
       12     12        27      412        27
       20     20        27      409        27
       50     50        26      397        26
      100    100        25      377        25
      200    200        21      337        21
      400    400        15      257        15
      600    600         8      177         8
      700    700         5      137         5
      720    720         4      129         4
      721    720         4      129         4
      722    722         4      128         4
      750    750         3      117         3
      800    800         1       97         1
      820    820         1       89         1
      821    820         1       89         1
      822    822         0       88         0
     1042   1042         0       68         0
     2057   2056         0        1         0
     2058   2058         0        0         0

## Candidate equality data

Necessary integer splits only. No realizability is asserted.

       P    d = m      copies    total
       0      822           0      822
       1      792          30      822
       2      762          60      822
       3      732          90      822
       4      702         120      822
       5      672         150      822
       6      642         180      822
       7      612         210      822
       8      582         240      822
       9      552         270      822
      10      522         300      822
      11      492         330      822
      12      462         360      822
      13      432         390      822
      14      402         420      822
      15      372         450      822
      16      342         480      822
      17      312         510      822
      18      282         540      822
      19      252         570      822
      20      222         600      822
      21      192         630      822
      22      162         660      822
      23      132         690      822
      24      102         720      822
      25       72         750      822
      26       42         780      822
      27       12         810      822

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P700.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S700
    structure Table where
      p : Nat
      delta : Int
      e : Nat
      ledger : (p:Int)+delta+e=1540
    def bad (x : Table) : Nat := if x.e=1540 then 0 else 1
    def paid (x : Table) : Nat := if x.delta=0 then 0 else 1
    def oddFix (x : Table) : Nat := if x.delta%2=0 then 0 else 1
    def oddE (x : Table) : Nat := x.e%2
    def loss (x : Table) := x.p+paid x-bad x
    theorem entry (x : Table) : bad x + loss x = x.p + paid x  /\ 
        oddE x <= bad x  /\  oddE x <= x.p + oddFix x  /\ 
        (oddE x=0  ->  2*bad x+oddFix x <= x.p+2*paid x) := by
      have e := x.ledger
      unfold loss oddE bad paid oddFix
      split <;> split <;> split <;> omega
    def tot (s : List Table) (f : Table  ->  Nat) := (s.map f).sum
    theorem aggregate (s : List Table) :
        tot s bad + tot s loss = tot s Table.p + tot s paid  /\ 
        tot s oddE <= tot s bad  /\ 
        tot s oddE <= tot s Table.p + tot s oddFix  /\ 
        (tot s oddE=0  ->  2*tot s bad+tot s oddFix <= tot s Table.p+2*tot s paid) 
        := by
      induction s with
      | nil => simp [tot]
      | cons x xs ih =>
        have h := entry x
        simp only [tot,List.map_cons,List.sum_cons] at ih |-
        omega
    def Outcome (P d m b B loss : Nat) : Prop :=
      b+loss=30*P+d  /\  822 <= b  /\  822+loss <= 30*P+d  /\ 
      (B=0  ->  2058 <= b  /\  4116+m <= 30*P+2*d  /\  2084 <= 5*P+2*d)  /\ 
      (0 < B  ->  822 <= B  /\  822 <= 30*P+m  /\  (m <= 4  ->  116 <= P+m))
    theorem join (s : List Table) (P : Nat) (cp : tot s Table.p=30*P)
        (binary : 0 < tot s oddE  ->  822 <= tot s oddE)
        (spectral : tot s oddE=0  ->  2058 <= tot s bad  /\  2084 <= 5*P+2*tot s 
        paid)
        (quiet : 0 < tot s oddE  ->  tot s oddFix <= 4  ->  116 <= P+tot s oddFix) 
        :
        Outcome P (tot s paid) (tot s oddFix) (tot s bad) (tot s oddE) (tot s loss)
         := by
      have h := aggregate s
      unfold Outcome
      omega
    theorem consequences (P d m b B l : Nat) (res : Outcome P d m b B l) :
        (m=0  ->  d=0  ->  116 <= P)  /\ 
        (m <= 821  ->  d <= 2057  ->  0 < P)  /\ 
        (P=0  ->  822 <= m  \/  2058 <= d)  /\ 
        (m=0  ->  2084 <= 5*P+2*d  \/  116 <= P) := by
      unfold Outcome at res
      omega
    theorem frontier (P d m b B l : Nat) (res : Outcome P d m b B l)
        (small : 30*P+d=822) 
        (nested : m <= d) (raw : B <= b  /\  B <= 30*P+m) :
        B=822  /\  b=822  /\  l=0  /\  m=d  /\  P <= 27  /\  12 <= m := by
      unfold Outcome at res
      omega
    #print axioms entry
    #print axioms aggregate
    #print axioms join
    #print axioms consequences
    #print axioms frontier
    end S700

