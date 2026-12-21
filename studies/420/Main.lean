import Std
namespace Study420

theorem oddRoot (K q L n E g : Nat) (has : 1 ≤ K)
    (tree : 4*q+1 ≤ K) (area : 400 ≤ n+2*q)
    (pairs : 20*L + K ≤ K*K) (slots : 5*L ≤ 57*K)
    (degrees : 7*n+50*K ≤ 2*E+2*L)
    (base : 24*E ≤ 30*g) (bonus : 36*E ≤ 30*g+684*K) :
    1688 ≤ g := by
  by_cases a : K ≤ 4
  · have h := Nat.mul_le_mul_left K a
    omega
  by_cases b : K ≤ 65
  · have h := Nat.mul_le_mul_left K b
    omega
  · omega

theorem charge (N L S e B W : Nat) (a : 2*e+L = 8*N+S)
    (b : e ≤ B+7*L+9*S) (c : 72*e+126*L+6*B ≤ W) :
    288*N+36*S+90*L ≤ W ∧ 312*N+45*L ≤ W+15*S ∧
    5184*N+990*L ≤ 17*W := by omega

theorem component (N L S W g : Nat) (u : 100 ≤ N)
    (cost : W ≤ 30*g) (a : 312*N+45*L ≤ W+15*S)
    (b : 5184*N+990*L ≤ 17*W)
    (out : 165*N+15*S ≤ N*N+6500+13*L)
    (star : N = 100 → 630*N ≤ 2*W) : 1050 ≤ g := by
  by_cases b0 : N = 100
  · have := star b0
    omega
  by_cases b1 : N = 101
  · subst N
    omega
  by_cases b2 : N = 102
  · subst N
    omega
  by_cases b3 : N = 103
  · subst N
    omega
  · omega

theorem result (P g K : Nat) (balance : g+P=266266000)
    (odd : 1 ≤ K → 1688 ≤ g)
    (ev : K=0 → 0 < g → g ≤ 1049 → 1050 ≤ g) :
    (g=0 ∨ 1050 ≤ g) ∧ (P ≤ 266264950 ∨ P = 266266000) ∧
    (266264313 ≤ P → K = 0) := by
  by_cases a : 1 ≤ K
  · have := odd a
    omega
  · by_cases b : 0 < g ∧ g ≤ 1049
    · have := ev (by omega) b.1 b.2
      omega
    · omega

-- audit
#print axioms oddRoot
#print axioms charge
#print axioms component
#print axioms result
end Study420
