# An endpoint test for ordered deletion

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

While the weight sum stays within the graph order, failure of the deletion inequality at the largest starting size implies failure throughout the interval.

## V   Copy incidences and obstructions

Start with s deleted vertices, then delete vertices of current degree below k one at a time. In any prefix of length x, edges into the initial set plus internal prefix edges counted once total at least x times the difference of 58 and k, by Study 741.

Use weight two on the starting set and one on the prefix. With n equal to 3250, Study 742 gives the following quantities.

    v=2s+x      G=n(233-4k)-115v      W=n(4s+x)-v^2
    x G^2 <= 225(n-x) W      if G>0

## Difference in starting size

Increase s to t and write w for twice t plus x. The variance increment is the product of w less v and twice n less w and v. Hence W does not decrease when w is at most n, while G does not increase. It suffices to test positive G and strict violation at t.

No monotonicity in x is assumed. Any longer deletion sequence would contain the tested prefix of exactly this length.

## Scope of verification

Lean proves variance monotonicity and backward propagation of strict exclusion over natural numbers.

At each starting size find the first strict violation and list the preceding upper limit.

## Maximum prefixes at four thresholds

At each starting size find the first strict violation and list the preceding upper limit.

          s      k13      k16      k19      k22
        900       43       53       69       93
       1000       51       65       86      121
       1050       57       73       97      139
       1078       60       77      104      150
       1079       60       77      104      151
       1080       60       77      104      151
       1081       60       77      105      152
       1082       60       78      105      152
       1084       60       78      105      153
       1088       61       79      106      155
       1095       61       80      108      158
       1110       63       82      112      166
       1135       66       87      119      179

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P792.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S792
    def W (s x : Nat) := 3250*(4*s+x)-(2*s+x)*(2*s+x)
    def G (s x k : Nat) := 3250*(233-4*k)-115*(2*s+x)
    def fails (s x k : Nat) : Prop :=
      225*(3250-x)*W s x < x*(G s x k*G s x k)
    theorem variance (s t x : Nat) (h : s <= t) (b : 2*t+x <= 3250) :
        W s x <= W t x := by
      let v := 2*s+x
      let w := 2*t+x
      have p : w*w <= v*v+6500*(w-v) := by
        calc
          w*w = (v+(w-v))*(v+(w-v)) := by
            rw [Nat.add_sub_of_le (show v <= w by unfold v w; omega)]
          _ = v*v+(v+(v+(w-v)))*(w-v) := by
            simp only [Nat.add_mul, Nat.mul_add,Nat.mul_comm (w-v) v]
            omega
          _ <= _ := Nat.add_le_add_left (Nat.mul_le_mul_right _
            (show v+(v+(w-v)) <= 6500 by unfold v w; omega)) _
      unfold v w at p
      unfold W
      omega
    theorem back (s t x k : Nat) (a : s <= t) (b : 2*t+x <= 3250)
        (p : fails t x k) : fails s x k := by
      have c : G t x k <= G s x k := by unfold G; omega
      exact Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (variance s t x a b))
        (Nat.lt_of_lt_of_le p (Nat.mul_le_mul_left x (Nat.mul_le_mul c c)))
    #print axioms variance
    #print axioms back
    end S792

