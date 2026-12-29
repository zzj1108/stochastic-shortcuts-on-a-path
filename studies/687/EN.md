# Two spectral estimates for overlapping neighborhood counts

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Study 685 requires control of a sum of two neighborhood counts. We allow complete overlap and apply a second moment estimate for the same adjacency operator first to the bad directions and then to the double counts. Keeping the complement factor of the tail improves the estimate before rounding.

## 1   Centered vectors

Put n equal to 3250. The host adjacency A has operator norm eight off constants since its other eigenvalues are seven and negative eight. For sets S and C of sizes s and c let v be the sum of their indicators. Overlap gets weight two.

    sum v=s+c      sum v^2=s+c+2 card(S intersect C) <= s+3c

Let W be the vertices where Av reaches at least 57 minus k and write w for its size. When the threshold exceeds the mean, subtract the respective averages from the indicator of W and from v. Apply Cauchy to the resulting inner product.

    a=n(57-k)-57(s+c)       p=64[n(s+3c)-(s+c)^2]
    w a^2 <= (n-w)p        w <= floor(np/(p+a^2))

Before squaring the lower bound is wa divided by n. Squared norms are w times the complement size divided by n and at most p divided by 64n respectively. The case of zero w holds directly.

## 2   Keeping the two inputs distinct

Fix the exceptional endpoints S. Write U(s,c,k) for the floor above. First use S alone, setting c to zero. This bounds the size of the direction set C having at most k good neighbors by D. Only now add C.

    D=U(s,0,k)       w <= U(s,D,k)

Replacing the actual c by D needs monotonicity. If twice s plus c plus D is at most three times n, the increase inside the brackets is D minus c times three times n minus twice s minus c minus D, nonnegative. Meanwhile a decreases, so relaxation is valid if the final gap remains positive.

## 3   Why the joint count matters

A vertex meeting the same member in S and C needs two contributions. The union alone would undercount. Summing the indicators retains the threshold and puts all dependence in the overlap term. We use the worst case of overlap at most c without assuming independence.

## 4   Verification

Lean derives the integer bound from the cleared mixing inequality and checks the relaxation direction. The program tests every allowed c in each sample, including failure of the next integer. The operator norm follows from the host parameters.

## Two-stage neighborhood tails

Compare the first and second estimates. The last column clears denominators in the second gap.

         s    k       C       W       gap
       800    6      27      31    118611
       800    7      29      34    115247
       800    8      31      36    111883
      1200    6      53      65     94329
      1200    7      56      70     90908
      1200    8      60      76     87430
      1600    6      95     135     69135
      1600    7     104     153     65372
      1600    8     114     175     61552
      1800    6     130     212     55740
      1800    7     144     249     51692
      1800    8     160     298     47530
      1900    6     153     276     48729
      1900    7     172     336     44396
      1900    8     193     417     39949
      2057    6     203     464     36930
      2057    7     231     608     32084
      2057    8     265     830     26896

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P687.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S687
    def energy (s c : Nat) := 64*(3250*(s+3*c)-(s+c)^2)
    def gap (s c k : Nat) := 3250*(57-k)-57*(s+c)
    def upper (s c k : Nat) :=
      3250*energy s c/(energy s c+(gap s c k)^2)
    theorem ratio (w p a : Nat) (pos : 0 < a)
        (le : w <= 3250) (h : w*a^2 <= (3250-w)*p) :
        w <= 3250*p/(p+a^2) := by
      have q := Nat.mul_le_mul_right p le
      have r : 0 < a^2 := Nat.pow_pos pos
      apply (Nat.le_div_iff_mul_le (show 0 < p+a^2 by omega)).mpr
      rw [Nat.mul_add]
      rw [Nat.sub_mul] at h
      omega
    theorem twoStage (w s c k : Nat)
        (pos : 0 < gap s c k)
        (le : w <= 3250)
        (h : w*(gap s c k)^2 <= (3250-w)*energy s c) :
        w <= upper s c k := ratio w _ _ pos le h
    theorem relax (w x y p q : Nat) (le : w <= 3250)
        (large : 0 < y) (a : y <= x) (b : p <= q)
        (h : w*x^2 <= (3250-w)*p) :
        w <= 3250*q/(q+y^2) := by
      have s := Nat.mul_le_mul_left w (Nat.mul_le_mul a a)
      have t := Nat.mul_le_mul_left (3250-w) b
      rw [Nat.pow_two] at h
      exact ratio _ _ _ large le (by rw [Nat.pow_two]; omega)
    #print axioms ratio
    #print axioms twoStage
    #print axioms relax
    end S687

