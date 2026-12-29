# Four integer intervals excluding 2223

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

For each endpoint size from zero to 2223 a threshold yields strict separation in Study 738.

## IV   Spectra and boundaries in the even branch

Suppose b is at most 2223, so s is at most 2223. For each s choose k below and use D of Study 736, J of Study 737 and y,R,N of Study 738. All divisions round down.

    [0,1934] 9    [1935,2044] 7    [2045,2116] 6    [2117,2223] 5

To avoid sign distortion from natural subtraction, check the centre gap and R for positivity. Deduct the tail and centre terms only after adding every positive term in the initial value. Strict positivity rules out final truncation.

    2D <= 3250       J < 600       N <= 2yR
    N^2 > y(3250-y)p(D)

## Exclusion and boundary

An actual family would have j at most J and x at least y. Study 738 propagates strict separation to x, contradicting Study 736. Thus b is at least 2224. At test budget 2224 both sizes 2112 and 2113 escape all thresholds four to nine. This only diagnoses the test.

## Scope of verification

The Lean kernel enumerates 2224 inputs, checking denominator conditions, positivity, monotonicity range and strict comparison.

Signed integer computation starts from original charges and searches for surviving sizes at the next budget.

## Minimum gaps on the four intervals

Signed integer computation starts from original charges and searches for surviving sizes at the next budget.

      first   last   k   min y    argmin        least square gap
          0   1934   9     156      1933           870315669925
       1935   2044   7     312      2043           511293568500
       2045   2116   6     363      2115            34112718640
       2117   2223   5     388      2117          2679732066960

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P739.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S739
    def choose (s : Nat) := if s <= 1934 then 9 else if s <= 2044 then 7 else if s 
        <= 2116 then 6 else 5
    def budget (s k : Nat) := min s (min ((4446-s)/k) (4*(2223-s)/(k-3)))
    def valid (s : Nat) : Bool :=
      let k := choose s
      let V := 64*s*(3250-s)
      let g := 3250*(57-k)-57*s
      let D := 3250*V/(V+g*g)
      let y := 600-budget s k
      let p := V+64*D*(3250-D)+2*(3250*(k-1)+s)*D
      let R := 3250*(56-k)-57*(s+D)
      let N := R*y+3250*600*(k-3)-3250*(4*(2223-s)+(k-4)*D)
      decide (4 <= k  /\  k <= 9  /\  0 < g  /\  2*D <= 3250  /\  0 < y  /\ 
        0 < R  /\  0 < N  /\  N <= y*R+y*R  /\  y*(3250-y)*p < N*N)
    theorem scan : forall  i : Fin 2224, valid i.val = true := by decide +kernel
    #print axioms scan
    end S739

