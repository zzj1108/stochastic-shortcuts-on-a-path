# Finite population variance of centre adjacency

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

Keeping the exact second moment for small centre sets lowers the joint variance bound. The replacement polynomial increases throughout the nonnegative range.

## IV   Spectral constraints on even tables

Retain Study 789 and put n equal to 3250, with s and c the sizes of S and C. Let e count directed edges inside C. Since the square of A equals 56 times identity less A plus the all-ones matrix, the centered centre adjacency count satisfies

    n ||a*||^2 = n(56c-e+c^2)-57^2 c^2 <= (56n+c)c

The saving over the factor-64 estimate of Study 736 is at least c times the difference between eight times n and 65 times c. One can take the smaller bound for larger sets. The critical centre sets used here lie well below 400.

## Using the covariance

For q retain V equal to 64s times the difference of n and s. By Studies 735 and 736 use positive g and the centre cap D to obtain

    g=n(57-k)-57s      D=floor(nV/(V+g^2)) >= c
    n ||(q+a)*||^2 <= p(D)=V+(56n+D)D+2[n(k-1)+s]D

Every coefficient in the substitution is nonnegative. On any x vertices the sum times n, reduced by 57 times the sum of s and D times x, has positive part squared at most x times the difference of n and x times p. This step permits dependence of the two counts.

## Scope of verification

Lean checks cancellation in the scaled moment, the improvement criterion and monotonicity of the joint bound.

Evaluate the integral centre cap and its variance saving at threshold five.

## Saving on the centre term

Evaluate the integral centre cap and its variance saving at threshold five.

         s       D      previous        revised       saving
      1000      36       7405056        6553296       851760
      1500      76      15438336       13837776      1600560
      1800     118      23652864       21489924      2162940
      1900     138      27485184       25135044      2350140
      2000     163      32203584       29692569      2511015
      2049     177      34810944       32245329      2565615
      2050     177      34810944       32245329      2565615
      2100     194      37943296       35345636      2597660
      2117     200      39040000       36440000      2600000
      2118     200      39040000       36440000      2600000
      2119     201      39222336       36622401      2599935
      2228     247      47471424       45015009      2456415

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P790.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S790
    theorem cancel (c e : Int) :
        3250*(56*c-e+c*c)-3249*(c*c)=182000*c+c*c-3250*e := by omega
    theorem saving (c : Int) :
        64*(c*(3250-c))-(182000+c)*c=c*(26000-65*c) := by
      simp only [Int.mul_sub,Int.add_mul,Int.mul_assoc,Int.mul_left_comm c 65]
      omega
    def p (v u c : Nat) := v+(182000+c)*c+2*u*c
    theorem monotone (v u c D : Nat) (a : c <= D) : p v u c <= p v u D := by
      have b := Nat.mul_le_mul (Nat.add_le_add_left a 182000) a
      have e := Nat.mul_le_mul_left (2*u) a
      unfold p
      omega
    #print axioms cancel
    #print axioms saving
    #print axioms monotone
    end S790

