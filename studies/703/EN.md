# Why a heavy vertex needs a crossing edge

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Under strict sparsity every vertex above half distance must meet a low vertex. The proof charges every cancellation at its private rows.

## I   Rectangular annihilation and small covers

Use Study 701 with four times t below g squared. Let W consist of heavy vertices, of size w, and let a be the least integer above half distance. By the cover theorem L is independent. Heavy degrees sum to at least wa while the total degree is below half g squared, so w is below g.

Suppose a heavy i has no crossing neighbour. The word K_i of Study 702 vanishes on L and must be zero by distance. Thus every private row must cancel the whole row of i. This uses both existence and uniqueness of the zero extension.

## Returning costs to columns

At least g minus w private rows each require at least a ones from L. Distinct private rows share no L column since they already share i. The L degrees thus supply the first cost below. We add W and L degrees, counting both endpoints of each crossing edge exactly as the degree sum requires.

    2t >= (g-w)a + wa = ga > g^2/2

The contradiction makes each heavy vertex necessary in this cover, which is inclusion-minimal. Arbitrary covers may have redundant high-degree vertices, so the cancellation argument is essential.

## Scope of verification

Lean checks the two disjoint degree budgets and the cancellation contradiction.

At g equal to 58 use the smallest permitted heavy degree and compute the cost of a root with no crossing neighbour.

## Minimum cost of a root without crossing neighbours

At g equal to 58 use the smallest permitted heavy degree and compute the cost of a root with no crossing neighbour.

      w  root    inside sum    outside sum    total
     31    30           930            810     1740
     32    30           960            780     1740
     33    30           990            750     1740
     34    30          1020            720     1740
     35    30          1050            690     1740
     36    30          1080            660     1740
     37    30          1110            630     1740
     38    30          1140            600     1740
     39    30          1170            570     1740
     40    30          1200            540     1740
     41    30          1230            510     1740
     42    30          1260            480     1740
     43    30          1290            450     1740
     44    30          1320            420     1740
     45    30          1350            390     1740
     46    30          1380            360     1740
     47    30          1410            330     1740
     48    30          1440            300     1740
     49    30          1470            270     1740
     50    30          1500            240     1740
     51    30          1530            210     1740
     52    30          1560            180     1740
     53    30          1590            150     1740
     54    30          1620            120     1740
     55    30          1650             90     1740
     56    30          1680             60     1740
     57    30          1710             30     1740

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P703.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S703
    theorem short (g w a t : Nat) (p : g < 2*a)
        (q : w*a <= 2*t) (r : 4*t < g*g) : w < g := by
      apply Nat.lt_of_not_ge
      intro b
      have z := Nat.mul_le_mul (show g <= w by omega) (show g <= 2*a by omega)
      rw [Nat.mul_left_comm w] at z
      omega
    theorem essential (g w a t u v : Nat) (p : g < 2*a)
        (s : w < g) (r : 4*t < g*g)
        (i : w*a <= u) (j : (g-w)*a <= v) (h : u+v=2*t) : False := by
      have e : (g-w)*a+w*a=g*a := by rw [<- Nat.add_mul]; congr 1; omega
      have z := Nat.mul_le_mul_left g (show g <= 2*a by omega)
      rw [Nat.mul_left_comm g] at z
      omega
    #print axioms short
    #print axioms essential
    end S703

