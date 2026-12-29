# The 722 bound and a two-branch theorem for Petersen counts and exchange corrections

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In a hypothetical Moore graph of degree 57 and diameter two at least 722 separated tables differ from 1540 in their even-transport count. For P induced Petersen copies and d tables with nonzero exchange correction, thirty times P plus d is at least 722. Keeping odd corrections and multiplicity losses yields necessary conditions for zero copies.

## 1   Four distinct counts

Each unordered nonedge indexes one table. Write e for even permutations among 3080 separated choices, T for the total transpositions of these transports and p for copies containing both endpoints. Copies are counted once per vertex set. Write delta for T minus e. Studies 443 and 621 as revised give

    p+delta+e=1540       sum p=30P

Use b, B, d and m respectively for counts of deviations from 1540, odd e, nonzero corrections and odd corrections. B is at most b and m at most d. Corrections may be negative and one permutation may contain several transpositions.

## 2   Two independent routes

For positive B the deletion and common-cover arguments of Studies 675 to 678 give B at least 722. Each odd position requires odd p or odd correction, hence

    722 <= B <= 30P+m

For zero B, spectral rank and connected cores in Study 674 give b at least 1066. Every uncorrected deviation uses at least two copy incidences. Every odd correction uses at least one even if the table does not deviate, since p and the correction have the same parity. Together with the closure argument of Study 679 this gives

    2132+m <= 30P+2d       3220 <= 10P+8d

These two inequalities are asserted jointly only in the even branch. Its larger copy bound cannot be applied directly to the branch containing odd tables.

## 3   Retaining repetition and cancellation

Define the loss at a table as p plus the nonzero correction indicator minus the deviation indicator. If both contributions vanish, Section 1 forces no deviation. Thus every loss is nonnegative. Write L for total loss.

    722 <= b = 30P+d-L       30P+d >= 722+L

A single copy canceled by a correction of negative one loses two units. Two copies without correction lose one. Thus a union bound can discard multiplicity information useful for stronger guarantees.

If thirty times P plus d equals 722 then B and b both equal 722 and loss vanishes. Each deviation is either a single copy with no correction or an odd correction without copies. No two copies can share a nonedge.

## 4   What follows for global positivity

If P vanishes, Section 1 gives B equal to m and b equal to d. Either at least 722 corrections are odd, or all are even and at least 1066 are nonzero. In particular d at most 721 forces positive P. Simultaneous bounds of 721 on m and 1065 on d would also suffice.

Neither large correction regime has been excluded. Unconditional Petersen positivity and existence of a degree 57 Moore graph remain undecided here. The table uses only this batch of inequalities. In small correction ranges combine them with the stronger applicable bounds of Study 660.

## 5   Formal scope

Lean proves entrywise and aggregate accounting for arbitrary finite table lists and derives the synthesis under explicit double counting and branch hypotheses. The graph and spectral proofs have not all been encoded into one Lean theorem from graph axioms. The replay program cross-checks a finite range of signed corrections.

## Bounds from this batch alone

For the odd branch use the largest even correction parity count. The even column drops the odd correction term.

        d  max m      odd     even   uniform
        0      0       25      322        25
        3      2       24      320        24
        4      4       24      319        24
        7      6       24      317        24
        9      8       24      315        24
       28     28       24      300        24
       36     36       23      294        23
       50     50       23      282        23
      100    100       21      242        21
      200    200       18      162        18
      300    300       15       82        15
      400    400       11       45        11
      500    500        8       38         8
      600    600        5       32         5
      700    700        1       25         1
      720    720        1       24         1
      721    720        1       23         1
      722    722        0       23         0
     1066   1066        0        0         0

## Independent scan of table accounts

Multiplicities run from zero to 249 and corrections from negative 1540 to 1540. The Lean entry proof is unrestricted.

      d    m    b    h   tight     cases
      0    0    0    0       1         1
      0    0    1    0       0       124
      0    0    1    1       0       124
      0    0    1    1       1         1
      1    0    0    0       0       124
      1    0    1    0       0    183086
      1    0    1    0       1      1540
      1    0    1    1       0    184625
      1    1    0    0       0       125
      1    1    1    0       0    184625
      1    1    1    1       0    183210
      1    1    1    1       1      1540

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P680.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S680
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
    theorem synthesis (s : List Table) (P : Nat)
        (copyCount : tot s Table.p=30*P)
        (binary : tot s oddE != 0  ->  722 <= tot s oddE)
        (spectral : tot s oddE = 0  ->  1066 <= tot s bad)
        (closure : tot s oddE = 0  ->  3220 <= 10*P+8*tot s paid) :
        722 <= tot s bad  /\  722+tot s loss <= 30*P+tot s paid  /\ 
        (722 <= 30*P+tot s oddFix  \/ 
          (2132+tot s oddFix <= 30*P+2*tot s paid  /\ 
            3220 <= 10*P+8*tot s paid)) := by
      have h := aggregate s
      by_cases a : tot s oddE=0
      * have b := spectral a
        have c := closure a
        omega
      * have b := binary a
        omega
    theorem zeroCase (P d m : Nat)
        (branch : 722 <= 30*P+m  \/  2132+m <= 30*P+2*d)
        (none : P=0) : 722 <= m  \/  1066 <= d := by omega
    #print axioms entry
    #print axioms aggregate
    #print axioms synthesis
    #print axioms zeroCase
    end S680

