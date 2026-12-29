# Pricing minimal covers under even degrees

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Any inclusion-minimal cover smaller than the distance satisfies the product bound. An odd distance gap and even degrees force an extra half-cover cost.

## I   Rectangular annihilation and small covers

Let J be as in Study 701 and W an inclusion-minimal cover of size w below g. Minimality means that every member has an outside neighbour. Study 702 applies without any quarter-square restriction.

Let b equal g minus w, with c crossings and e internal edges. Crossing degrees are at least b. For odd b and even J degrees each covered vertex has total degree at least b plus one. The outside degree sum is exactly c, so

    2t = (c+2e)+c >= w(b+1)+wb

For even w equality makes every crossing degree b and the internal graph a perfect matching. Yet Study 706 makes every kernel word one throughout W, forcing no internal edges by recovery. Equality is therefore excluded for nonempty even w.

At distance 58 with w equal to 29 the floor is 856. It applies after stripping redundant vertices from any larger cover.

## Scope of verification

Lean checks the local and aggregate odd-gap inequalities.

For distance 58 compare the two thresholds, then impose even total size.

## Cover sizes

For distance 58 compare the two thresholds, then impose even total size.

      w   gap   product    degree floor    even total
     15    43       645             653           654
     16    42       672             672           672
     17    41       697             706           706
     18    40       720             720           720
     19    39       741             751           752
     20    38       760             760           760
     21    37       777             788           788
     22    36       792             792           792
     23    35       805             817           818
     24    34       816             816           816
     25    33       825             838           838
     26    32       832             832           832
     27    31       837             851           852
     28    30       840             840           840
     29    29       841             856           856
     30    28       840             840           840
     31    27       837             853           854
     32    26       832             832           832
     33    25       825             842           842
     34    24       816             816           816
     35    23       805             823           824
     36    22       792             792           792
     37    21       777             796           796
     38    20       760             760           760
     39    19       741             761           762
     40    18       720             720           720
     41    17       697             718           718
     42    16       672             672           672
     43    15       645             667           668

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P707.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S707
    theorem point (b k : Nat) (h : b <= k) (o : b%2=1)
        (e : k%2=0) : b+1 <= k := by omega
    theorem budget (w b t c e : Nat)
        (h : w*b <= c) (q : w*(b+1) <= c+2*e)
        (edges : t=c+e) : w*b+(w+1)/2 <= t := by
      rw [Nat.mul_add,Nat.mul_one] at q
      omega
    theorem collision (w b t c e : Nat)
        (p : w*b <= c) (q : w*(b+1) <= c+2*e)
        (edges : t=c+e) (nonempty : 0 < w)
        (recover : c=w*b  ->  e=0) : 2*(w*b)+w < 2*t := by
      rw [Nat.mul_add,Nat.mul_one] at q
      omega
    #print axioms point
    #print axioms budget
    #print axioms collision
    end S707

