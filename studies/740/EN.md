# Exact loss and equality conditions on even tables

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

With all tables even, thirty times the Petersen count plus twice the correction count is at least 4448 plus the odd correction count. Two integer losses account for all slack.

## IV   Spectra and boundaries in the even branch

On a table let p count Petersen copies through its pair, t be the correction, h the departure indicator and z the indicator of nonzero correction. By Study 700, p plus t equals 1540 minus e. Even e gives matching parity w of p and t.

    L = floor(p/2) + z - h >= 0

At zero z a departure requires p at least two. Zero loss then requires exactly two, with zero copies on a normal table. At unit z zero loss requires a departure and p at most one. In particular correction minus one cancels a single copy and always costs at least one unit.

## Retaining cancellations in the sum

Write d for nonzero corrections, m for odd corrections and P for copies. Each copy contains thirty nonedges. Use Study 739 to separate local losses from surplus departures.

    30P + 2d = 4448 + m + 2(b-2224) + 2 sum L

Equality therefore excludes every minus-one correction. At zero corrections this identity alone gives 149. The next part strengthens it using vertex incidences.

## Scope of verification

Lean verifies the table decomposition, zero-loss classification and aggregate elimination.

For each small correction enumerate multiplicities and list those permitting zero loss.

## Zero-loss entries

For each small correction enumerate multiplicities and list those permitting zero loss.

       delta     p allowed
          -7     [1]
          -6     [0]
          -5     [1]
          -4     [0]
          -3     [1]
          -2     [0]
          -1     []
           0     [0, 2]
           1     [1]
           2     [0]
           3     [1]
           4     [0]
           5     [1]
           6     [0]
           7     [1]

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P740.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S740
    theorem entry (p : Nat) (t : Int) (a : ((p:Int)+t)%2=0) :
        let h : Nat := if (p:Int)+t=0 then 0 else 1
        let z : Nat := if t=0 then 0 else 1
        let L := p/2+z-h
        p+2*z=2*h+p%2+2*L  /\ 
        (L=0  iff  (z=0  /\  (p=0  \/  p=2))  \/  (z=1  /\  h=1  /\  p<=1))  /\ 
        (t = -1  ->  1 <= L) := by
      dsimp
      split <;> split <;> omega
    theorem balance (P d m b L : Nat) (f : 2224 <= b)
        (h : 30*P+2*d=2*b+m+2*L) :
        30*P+2*d=4448+m+2*(b-2224)+2*L  /\  (d=0  ->  149 <= P) := by omega
    #print axioms entry
    #print axioms balance
    end S740

