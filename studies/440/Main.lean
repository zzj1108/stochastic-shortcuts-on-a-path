import Std
namespace Study440

theorem basic (K n L E g : Nat) (h : 7*n+50*K ≤ 2*E+2*L)
    (a : 5*L≤57*K) (b : 20*L+K≤K*K) (c : 24*E≤30*g)
    (d : 36*E≤30*g+684*K) :
    420*n+1632*K≤150*g ∧ 630*n+1089*K≤150*g+9*(K*K) := by omega
theorem large (K n g : Nat) (h : n=3250 ∨ 117≤K)
    (m : 117≤K → 2223≤n)
    (a : 420*n+1632*K≤150*g) (b : 630*n+1089*K≤150*g+9*(K*K)) :
    8012≤g := by
  rcases h with t|t
  · omega
  · have := m t
    by_cases u : K≤164
    · have q := Nat.mul_le_mul_left K u
      omega
    · omega
theorem strengthened (S0 S1 S2 Z0 Z1 Z2 E0 a : Nat)
    (h : 36*E0 ≤ S0) (w : 72*E0 ≤ S0+Z0)
    (c : 2*Z0+3*Z2 ≤ 3*Z1) (r : S2+Z1 ≤ S1+Z2) (b : 24*a≤S2) :
    60*E0+24*a ≤ S0+S1 := by omega

theorem small (K n a L E E0 g : Nat)
    (h : 7*n+50*K≤2*E+2*L)
    (b : K≠38 → 8012+64*K+2*L≤7*n+2*a)
    (x : K=38 → 1486≤n ∧ 1501+6*L≤a+n)
    (c : E+a=E0+57*K) (d : 60*E0+24*a≤30*g) : 8012≤g := by
  by_cases k : K=38
  · have := x k
    omega
  · have := b k
    omega
theorem threshold (P g K : Nat) (s : P+g=266266000)
    (h : 1≤K → 8012≤g) : (1≤K → P≤266257988) ∧ (266257989≤P → K=0) := by
  by_cases k : 1≤K
  · have := h k
    omega
  · omega

-- audit
#print axioms basic
#print axioms large
#print axioms strengthened
#print axioms small
#print axioms threshold
end Study440
