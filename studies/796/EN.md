# Four degree levels and corrected endpoints

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

In the all-even branch four tails of the departure degree become a single cost per vertex. Each corrected high vertex incurs six additional units.

## V   Copy incidences and obstructions

At a vertex let t count Petersen copies, r departures and c nonzero corrections. Each copy supplies six nonneighbors there. An uncorrected departure needs at least two copies. Thus r is at most three times t plus c. For positive r and zero c the intersection argument of Study 679 also gives t at least four.

Let w count the thresholds among 13, 16, 19 and 22 attained by r. Positive w forces r at least ten plus three times w. Let z indicate that c and w are both positive.

    12[r>0]+3w+6z <= 3t+12[c>0]+(c-4)_+

## Two endpoint types

Without corrections and with positive w, three times t reaches ten plus three times w. Rounding to a multiple of three gives twelve plus three times w. With corrections, three times t plus the excess over four reaches r less four, hence six plus three times w when w is positive. The fixed twelve units cover the balance. Zero w uses only the base cost.

The fixed term is charged once per vertex. At r at least 22 the four levels together add twelve, recovering the highest charge of Study 744.

## Scope of verification

Lean proves the piecewise inequality for arbitrary natural degrees and multiplicities. Studies 679 and 689 supply the graph inputs.

Enumerate degrees through 60 and correction degrees up to degree plus four. Minimize the outlay for each endpoint type.

## Boundary values and surplus

Enumerate degrees through 60 and correction degrees up to degree plus four. Minimize the outlay for each endpoint type.

        r    tails    required    no fix     fixed    extra
        0        0           0         0        12       12
        1        0          12        12        12        0
        8        0          12        12        16        4
       11        0          12        12        19        7
       12        0          12        12        20        8
       13        1          15        15        21        6
       14        1          15        15        22        7
       15        1          15        15        23        8
       16        2          18        18        24        6
       18        2          18        18        26        8
       19        3          21        21        27        6
       21        3          21        21        29        8
       22        4          24        24        30        6
       23        4          24        24        31        7
       24        4          24        24        32        8
       25        4          24        27        33        9
       28        4          24        30        36       12
       60        4          24        60        68       44

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P796.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S796
    def tails (r : Nat) := (if 13 <= r then 1 else 0)+(if 16 <= r then 1 else 0)+
      (if 19 <= r then 1 else 0)+(if 22 <= r then 1 else 0)
    theorem threshold (r : Nat) : 0 < tails r  ->  10+3*tails r <= r := by
      unfold tails
      split <;> split <;> split <;> split <;> omega
    theorem price (r c t : Nat) (u : r <= 3*t+c) (b : 0 < r  ->  c=0  ->  4 <= t) :
        (if 0 < r then 12 else 0)+3*tails r+
          (if 0 < tails r  /\  0 < c then 6 else 0) <=
        3*t+(if 0 < c then 12 else 0)+(c-4) := by
      have p := threshold r
      repeat' first | split | omega
    #print axioms threshold
    #print axioms price
    end S796

