# Odd weights and internal faces with overlapping copies

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Allow arbitrary overlaps. Let I count odd triples inside a copy and E count repeated copy nonedges. Twenty times the copy count plus twice I is at most three times the odd triple count plus the odd table count and twice E.

## II   Overlaps and odd corrections

For nonedge multiplicity p let E sum the excess over one. Study 814 limits distinct copies to five shared nonedges. Write J for the number of unordered pairs of copies sharing at least one nonedge.

    E <= sum binom(p,2) <= 5J

Apply Study 812 to each copy. Discard all incidences of multiplicity at least two, paying p at each such position and at most twice E in total. Discard also the at most B single occurrences in H. The remaining single positions have odd correction by Study 801.

## Internal terms cost once

Keep the internal odd faces of each copy. Each retained edge whose parity is unmet needs an exterior term. Each retained edge belongs to just one copy so a term fills at most three positions. An internal term cannot repair a retained edge of another copy and belongs to just one copy by Study 814.

    20P <= 2E+B+I+3(F-I)       20P+2I <= 2L+B+3F

The last inequality uses the pointwise dominance of repeats by loss L from Study 800. This estimate is useful with copies and alone gives no positive floor at zero P.

## Scope of verification

Lean verifies the repeat allowance, triple budget and combination with aggregate loss.

Compare repeated cost, discarded incidences and pairwise intersection cost by multiplicity.

## Repetitions and intersections

Compare repeated cost, discarded incidences and pairwise intersection cost by multiplicity.

       p     repeats    discarded     pairs    slack
       0           0            0         0        0
       1           0            0         0        0
       2           1            2         1        0
       3           2            3         3        1
       4           3            4         6        2
       5           4            5        10        3
       6           5            6        15        4
       7           6            7        21        5
       8           7            8        28        6
       9           8            9        36        7
      10           9           10        45        8
      11          10           11        55        9
      12          11           12        66       10
      13          12           13        78       11
      14          13           14        91       12
      15          14           15       105       13
      16          15           16       120       14
      17          16           17       136       15

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P815.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S815
    theorem repeatCost (p : Nat) (a : 2 <= p) : p <= 2*(p-1)  /\ 
        2*(p-1) <= p*(p-1) := by
      have q := Nat.mul_le_mul_right (p-1) a
      omega
    theorem price (P E L B I F J : Nat) (e : E <= L) (f : I <= F)
        (a : 20*P <= 2*E+B+I+3*(F-I)) (b : E <= 5*J) :
        20*P+2*I <= 2*L+B+3*F  /\  20*P+2*I <= 10*J+B+3*F := by omega
    #print axioms repeatCost
    #print axioms price
    end S815

