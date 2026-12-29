# Joint deductions for centres and high degrees

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Prioritising all high-degree vertices in the 600-point cover gives an affine lower bound for the neighbour mass of the remainder.

## IV   Spectra and boundaries in the even branch

In the even branch let b count departures from 1540, s their endpoints, k at least four, r departure degree and F,C,D as in Study 736. Let j count vertices with r above k. Endpoint positivity, handshaking and Study 732 yield

    j <= J = min(s, floor((2b-s)/k), floor(4(b-s)/(k-3)))

Suppose J is below 600. Remove all high vertices from the cover of Study 734 and take any x equal to 600 minus j light vertices Z from what remains. Off the centres F plus r reaches 57. On centres only F at least 57 minus k is guaranteed. In both cases

    F + (r-4)_+ + (k-4)1_C >= 53

## Spending the tail once

High vertices are disjoint from Z and each already consumes at least k minus three tail units. The light tail is bounded by four times the difference of b and s less that consumption. Even charging all D centres to light vertices gives

    sum_Z F >= (56-k)x + 600(k-3) - 4(b-s) - (k-4)D

Replacing b by a common upper bound only increases J and total tail allowance. The centre cap depends solely on s,k.

## Scope of verification

Lean checks the two local thresholds and elimination of aggregate deductions.

Enumerate light degrees and centre membership and recover the smallest necessary allowance.

## Worst overlap deductions

Enumerate light degrees and centre membership and recover the smallest necessary allowance.

       k     noncentre    centre    saved per heavy
       4             0         0                1
       5             0         1                2
       6             0         2                3
       7             0         3                4
       8             0         4                5
       9             0         5                6
      10             0         6                7
      11             0         7                8
      12             0         8                9
      13             0         9               10
      14             0        10               11
      15             0        11               12
      16             0        12               13
      17             0        13               14

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P737.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S737
    theorem light (F r : Nat) (h : 57 <= F+r) : 53 <= F+(r-4) := by omega
    theorem centre (F k : Nat) (h : 57 <= F+k) : 53 <= F+(k-4) := by omega
    theorem aggregate (F x j k v u t : Nat) (a : x+j=600)
        (b : 53*x <= F+u+v) (h : u+(k-3)*j <= t) :
        53*x + (k-3)*600 <= F+v+t+(k-3)*x := by
      rw [<- a, Nat.mul_add]
      omega
    #print axioms light
    #print axioms centre
    #print axioms aggregate
    end S737

