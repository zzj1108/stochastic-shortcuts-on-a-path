# Kernel parity cuts the direction budget

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

The multiplier on cover surplus for exterior direction degree falls from g plus one to half g plus one, where g is 58 minus the cover size and at least two.

## II   Adaptive covers of odd tables

Use the crossing extension K_i of Study 709 with weight 58 plus r and a missing positions inside the cover. The host has odd degree so kernel weights are even. Hence r vanishes or is at least two. Crossing degree is g plus r plus a.

Assign each orientation of an exterior edge a distinct crossing. Let p count assignments to column i. At r zero its word is independent. A charged outside endpoint still meets the cover and hence must have a neighbour among the missing positions. By Study 708 each omitted vertex meets at most two word positions.

    r=0  ==>  p <= 2a

For r at least two, bounding p by crossing degree suffices for the unified bound. The denominator two comes from weight excess. No parity of the omission count is needed.

    2p <= (g+2)(r+a)      4h <= (g+2)(B-wg)

Here h counts exterior direction edges and B counts odd tables. At w equal to 29 and B equal to 870, the exterior degree cap drops from 870 to 449.

## Scope of verification

Lean checks the common slope for two types of defect and its linear aggregation.

At cover size 29 vary omissions for weight excess zero, two and four.

## Maximum usable amount by defect

At cover size 29 vary omissions for weight excess zero, two and four.

     excess   missing   crossing    usable    doubled cap
          0         0         29         0              0
          0         1         30         2             31
          0         2         31         4             62
          0         3         32         6             93
          0         4         33         8            124
          0         5         34        10            155
          0         6         35        12            186
          0         7         36        14            217
          0         8         37        16            248
          0         9         38        18            279
          2         0         31        31             62
          2         1         32        32             93
          2         2         33        33            124
          2         3         34        34            155
          2         4         35        35            186
          2         5         36        36            217
          2         6         37        37            248
          2         7         38        38            279
          2         8         39        39            310
          2         9         40        40            341
          4         0         33        33            124
          4         1         34        34            155
          4         2         35        35            186
          4         3         36        36            217
          4         4         37        37            248
          4         5         38        38            279
          4         6         39        39            310
          4         7         40        40            341
          4         8         41        41            372
          4         9         42        42            403

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P718.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S718
    theorem charge (g r a p : Nat) (h : 2 <= g) (par : r%2=0)
        (one : r=0  ->  p <= 2*a) (all : p <= g+r+a) :
        2*p <= (g+2)*(r+a) := by
      rw [Nat.add_mul]
      by_cases b : r=0
      * have l := Nat.mul_le_mul_right (r+a) h
        omega
      * have l := Nat.mul_le_mul_left g (show 2 <= r+a by omega)
        omega
    theorem add (g p q x y : Nat) (a : 2*p <= (g+2)*x)
        (b : 2*q <= (g+2)*y) : 2*(p+q) <= (g+2)*(x+y) := by
      rw [Nat.mul_add (g+2)]
      omega
    #print axioms charge
    #print axioms add
    end S718

