# Joint cost of flow support and truncation

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For real nonedge weights with bilateral angular conservation, excess flow positions and truncated degrees share four times the local slack at a centre.

## IV   Spectra and boundaries in the even branch

Place each nonzero nonedge at its unique common centre. At one centre let t count angular edges, l nonzero weighted degrees and n positive ordinary degrees with zero weighted sum. Let I indicate positive l and put u equal to t less n and I.

Cap ordinary degrees at two for the first class and three for the second. Write E for discarded degree. The class minima give the following bounds. If E is positive at least one retained degree strictly exceeds its minimum.

    l+E <= 2u+2I       E>0  ==>  l+E+1 <= 2u+2I

Thus at l at most two the discard is at most twice u. Above two use the first bound twice. Together these give

    2(l-2)_+ + E <= 4u

A matching at one centre has l twice t and E zero, giving equality. Adding the separate maxima would charge the same slack twice.

## Scope of verification

Lean checks both truncation cases and their joint bound.

Enumerate weights minus one, zero and one on all pairs of five labels, grouped by nonzero positions and slack.

## Small signed angular instances

Enumerate weights minus one, zero and one on all pairs of five labels, grouped by nonzero positions and slack.

      flow   slack    max cut   joint    cases
         0       0          0       0       31
         0       1          1       1       30
         0       5          5       5       12
         1       0          0       0      180
         1       1          2       2       30
         1       2          3       3      240
         1       5          6       6       30
         2       0          0       0      320
         2       1          1       1      960
         2       2          2       2     1700
         2       3          4       4      880
         2       4          4       4      480
         2       5          5       5      260
         2       6          7       7      280
         3       1          0       2      780
         3       2          2       4     2600
         3       3          3       5     3540
         3       4          4       6     3300
         3       5          5       7     2520
         3       6          6       8     1380
         3       7          8      10      300
         4       1          0       4      180
         4       2          1       5     1150
         4       3          2       6     2970
         4       4          3       7     5670
         4       5          4       8     6440
         4       6          6      10     4560
         4       7          7      11     2220
         4       8          9      13      300
         5       2          0       6      120
         5       3          2       8      690
         5       4          2       8     1644
         5       5          3       9     3110
         5       6          5      11     4820
         5       7          6      12     3960
         5       8          8      14     1260
         5       9         10      16      102

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P731.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S731
    theorem localCost (l n t I E : Nat)
        (f : I=if l=0 then 0 else 1)
        (h : l+2*n+E <= 2*t)
        (a : 0 < E  ->  l+2*n+E+1 <= 2*t) :
        n+I <= t  /\  2*(l-2)+E <= 4*(t-n-I) := by
      split at f <;> omega
    #print axioms localCost
    end S731

