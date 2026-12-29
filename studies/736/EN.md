# From centre covariance to aggregate excess on an arbitrary set

Zijia Zhang · 2026-12-29 · Working paper. Research, writing and formalization assisted by ChatGPT.

An estimate for aggregate excess of the neighbour sum on any set permits an explicit integer replacement for the unknown number of centres.

## IV   Spectra and boundaries in the even branch

In the notation of Study 735 take F equal to q plus a. On the centred subspace A has eigenvalues seven and minus eight. Each squared norm is thus at most 64 times its input. Keeping both diagonal terms and using the mixed estimate gives

    n ||F*||^2 <= p(c) = 64s(n-s)+64c(n-c)+2[n(k-1)+s]c

For any set Z of x points pair with its centred indicator and use Cauchy. Applying the same method first to q and C alone gives, for positive g below,

    g = n(57-k)-57s         V = 64s(n-s)
    c g^2 <= (n-c)V         c <= D = floor(nV/(V+g^2))

## Substitution of the integer bound

If k is at least one and twice D at most n then p is increasing on this interval. Substituting D reduces the excess and increases the right side. Square only a nonnegative substituted excess.

    [n sum_Z F - 57(s+D)x]_+^2 <= x(n-x)p(D)

The estimate accommodates sets with heterogeneous thresholds, retaining total actual departure degree.

## Scope of verification

Lean checks variance addition and the integer monotonicity step.

List centre bounds, mixed terms and old budgets allowing full overlap for four thresholds.

## Variance budgets

List centre bounds, mixed terms and old budgets allowing full overlap for four thresholds.

        s    k     D       mixed          new          old
      900    5    31      861800    142608296    151071296
      900    6    33     1131900    143286204    152080704
      900    7    35     1428000    143989600    153089600
      900    9    39     2098200    145472856    155105856
     1700    5   102     2998800    192188944    209426944
     1700    6   111     3984900    194924356    212961856
     1700    7   122     5172800    198236224    217268224
     1700    9   149     8254600    206465736    227772736
     2000    5   163     4890000    197093584    218283584
     2000    6   183     6679500    202600204    225200704
     2000    7   206     8858000    208990096    233092096
     2000    9   270    15120000    226614400    254694400
     2180    5   225     6831000    199677400    223662400
     2180    6   259     9546740    208411956    234337856
     2180    7   301    13051360    219147296    247320896
     2180    9   419    23614840    248817336    282588736

## Formal appendix   Definitions and proofs

Reading copy in ASCII. Use the accompanying Lean file for exact syntax and execution.

    P736.lean    |    Lean 4.19.0
    import Std
    set_option autoImplicit false
    set_option maxHeartbeats 8000000
    set_option maxRecDepth 8000
    namespace S736
    theorem addVar (v w z a b t : Int) (i : v <= a) (j : w <= b) (k : z <= t) :
        v+w+2*z <= a+b+2*t := by omega
    theorem grows (c d : Nat) (h : c <= d) (m : d+d <= 3250) :
        c*(3250-c) <= d*(3250-d) := by
      have t := Nat.mul_le_mul_left (d-c) (show c <= 3250-d by omega)
      rw [Nat.mul_comm (d-c) c] at t
      have u : 3250-c=(3250-d)+(d-c) := by omega
      rw [u, Nat.mul_add]
      have v := Nat.mul_le_mul_right (3250-d) (show c+(d-c) <= d by omega)
      rw [Nat.add_mul] at v
      omega
    #print axioms addVar
    #print axioms grows
    end S736

