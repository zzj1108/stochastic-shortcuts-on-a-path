# Intersection constraints on twenty-one witnesses

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

At excess at most 87 on a shortest cut, at most fourteen second-layer points have a small same-layer partner. Counting third-layer capacity alone permits more.

## IV   Common covers and directed cuts

Use X, Y and Z of Study 837. Mark y in Y if an H partner p in Y has H degree at most eight. By the injection of Study 777 at most seven of the 28 Z neighbors of y can cancel the p coordinate of AH. Choose exactly 21 nonzero Z rows per mark.

Write a for the number of marks, n for active rows and j for row loads. Two marks share at most one host neighbor, whence

    sum j=21a       sum j(j-1) <= a(a-1)
    441a^2 <= n sum j^2 <= n(a^2+20a)

## Consequences for small excess

By Study 776 we have 56n at most 116s. For s at most 87 this caps n at 180. The empty case is immediate. Otherwise cancel a to get 261a at most 3600, hence at most thirteen. Fourteen suffices for the next estimate.

## Scope of verification

Lean derives the size bound from witness pair counts and the sum of squares estimate.

Compare the column-capacity and second-moment bounds at different excesses.

## Second-moment restriction on third-layer rows

Compare the column-capacity and second-moment bounds at different excesses.

     excess   active cap   linear cap   moment cap
          0            0            0            0
          8           16           22            0
         16           33           45            1
         24           49           67            2
         32           66           91            3
         40           82          113            4
         48           99          136            5
         56          116          160            7
         64          132          182            8
         72          149          205           10
         80          165          227           11
         84          174          240           13
         85          176          243           13
         86          178          245           13
         87          180          248           13

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P838.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S838
    theorem marks (a n s J : Nat) (x : s <= 87) (b : 56*n <= 116*s)
        (c : J <= a*a+20*a) (d : 441*(a*a) <= n*J) : a <= 13 := by
      have u := Nat.mul_le_mul_right J (show n <= 180 by omega)
      apply Classical.byContradiction
      intro h
      have v := Nat.mul_le_mul_right a (show 14 <= a by omega)
      omega
    #print axioms marks
    end S838

