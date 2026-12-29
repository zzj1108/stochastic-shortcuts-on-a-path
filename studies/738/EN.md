# A one-end test for an affine minorant against a square root

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Slope and separation at the minimum light count rule out all possible high counts at once.

## IV   Spectra and boundaries in the even branch

Suppose x is at least a positive integer y and at most n. For nonnegative slope R and positive initial value N with twice yR at least N,

    y[N+R(x-y)]^2 - x N^2 = (x-y)[N(2yR-N)+yR^2(x-y)] >= 0

Consequently N squared strictly exceeding y times the difference n minus y times p gives strict separation throughout. Multiply by x, use n minus x at most n minus y and cancel positive y.

## Application to the centre estimate

Scale the affine bound of Study 737 by n and subtract the mean term of Study 736. Use the following parameters, allowing b to be the proposed common upper bound.

    y=600-J                R=n(56-k)-57(s+D)
    N=Ry+n[600(k-3)-4(b-s)-(k-4)D]

Passing this test forces excess above the spectral bound for every admissible high count. A positive starting value alone cannot replace the slope test since a constant line can be overtaken on the first half of the interval.

## Scope of verification

Lean proves the squared comparison and propagation of strict separation.

Enumerate small integer inputs and count slope successes and failures without the slope condition.

## Discrete slope test

Enumerate small integer inputs and count slope successes and failures without the slope condition.

      base    passes    failures w/o slope
        1      1120                3915
        2      2240                2755
        3      3300                2146
        4      3940                1795
        5      4320                1574
        6      4560                1418
        7      4740                1292
        8      4860                1201
        9      4980                1133
       10      5080                1086
       11      5120                1046
       12      5160                1005
       13      5200                 963
       14      5240                 923

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P738.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S738
    theorem step (y h N R : Nat) (a : N <= y*R+y*R) :
        (y+h)*(N*N) <= y*((N+R*h)*(N+R*h)) := by
      have e : h*(N*N) <= y*(N*(R*h))+y*((R*h)*N) := by
        calc
          _ = N*(N*h) := by ac_rfl
          _ <= (y*R+y*R)*(N*h) := Nat.mul_le_mul_right _ a
          _ = _ := by rw [Nat.add_mul]; ac_rfl
      simp only [Nat.add_mul, Nat.mul_add]
      omega
    theorem propagate (n x y N R p : Nat) (a : N <= y*R+y*R)
        (b : y <= x) (t : 0 < y) (c : y*(n-y)*p < N*N) :
        x*(n-x)*p < (N+R*(x-y))*(N+R*(x-y)) := by
      have s := step y (x-y) N R a
      rw [Nat.add_sub_of_le b] at s
      apply Nat.lt_of_mul_lt_mul_left
      apply Nat.lt_of_lt_of_le _ s
      calc
        y*(x*(n-x)*p) = x*(y*(n-x)*p) := by ac_rfl
        _ <= x*(y*(n-y)*p) := by
          exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ (Nat.mul_le_mul_left 
        _ (by omega)))
        _ < _ := Nat.mul_lt_mul_of_pos_left c (by omega)
    #print axioms step
    #print axioms propagate
    end S738

