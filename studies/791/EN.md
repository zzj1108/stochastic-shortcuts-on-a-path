# At least 2229 departures in the all-even branch

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

If every table contains an even number of even transports, at least 2229 counts differ from 1540.

## V   Copy incidences and obstructions

Take the cover of size at least 604 from Study 789. Remove the j vertices of departure degree above k and choose x equal to 604 less j among the rest. The tail sum of Study 732 is at most four times the difference of b and s. Each high vertex consumes at least k less three. Charging centres and the remaining tail to reach 53 as in Study 737 gives

    sum(q+a) >= (56-k)x+604(k-3)-4(b-s)-(k-4)D

Study 738 retains its slope with 604 replacing 600 in the intercept. Use p of Study 790 in the quadratic upper bound.

Suppose b is at most 2228, so s is at most 2228. For each s choose k below and use D of Study 736, J of Study 737 and y,R,N of Study 738. All divisions round down.

    [0,1938] 9    [1939,2049] 7    [2050,2118] 6    [2119,2228] 5

To avoid sign distortion from natural subtraction, check the centre gap and R for positivity. Deduct the tail and centre terms only after adding every positive term in the initial value. Strict positivity rules out final truncation.

    2D <= 3250       J < 604       N <= 2yR
    N^2 > y(3250-y)p(D)

## Exclusion and boundary

An actual family would have j at most J and x at least y. Study 738 propagates strict separation to x, contradicting Study 790. Thus b is at least 2229. At test budget 2229 size 2117 escapes all thresholds four to nine. This only diagnoses the test.

## Scope of verification

The Lean kernel enumerates 2229 inputs, checking denominator conditions, positivity, monotonicity range and strict comparison.

Signed integer computation starts from original charges and searches for surviving sizes at the next budget.

## Minimum gaps on the four intervals

Signed integer computation starts from original charges and searches for surviving sizes at the next budget.

      first   last   k   min y    argmin        least square gap
          0   1938   9     159      1937          1182083766500
       1939   2049   7     315      2048           794073734740
       2050   2118   6     367      2117           436615458240
       2119   2228   5     386      2119          1992780701860

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P791.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S791
    def choose (s : Nat) := if s <= 1938 then 9 else if s <= 2049 then 7 else if s 
        <= 2118 then 6 else 5
    def budget (s k : Nat) := min s (min ((4456-s)/k) (4*(2228-s)/(k-3)))
    def valid (s : Nat) : Bool :=
      let k := choose s
      let V := 64*s*(3250-s)
      let g := 3250*(57-k)-57*s
      let D := 3250*V/(V+g*g)
      let y := 604-budget s k
      let p := V+(56*3250+D)*D+2*(3250*(k-1)+s)*D
      let R := 3250*(56-k)-57*(s+D)
      let N := R*y+3250*604*(k-3)-3250*(4*(2228-s)+(k-4)*D)
      decide (4 <= k  /\  k <= 9  /\  0 < g  /\  2*D <= 3250  /\  0 < y  /\ 
        0 < R  /\  0 < N  /\  N <= y*R+y*R  /\  y*(3250-y)*p < N*N)
    theorem scan : forall  i : Fin 2229, valid i.val = true := by decide +kernel
    #print axioms scan
    end S791

