import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S657
theorem localFaces (d t : Nat) (a : 4 ≤ d)
    (b : 4*d ≤ 3*t) (c : t%2 = 0)
    (j : d = 4 → t%4 = 0) : 8 ≤ t := by omega

theorem partnerDegree (k n : Nat) (a : n = 2)
    (h : k ≤ 1) (b : k > 0) (e : k%n = 0) :
    False := by subst n; omega

theorem centers (m c : Nat) (x : 3*c ≤ m) :
    c ≤ m / 3 := by omega

theorem available (s a c r : Nat) (v : Nat) (u : s ≤ a+v)
    (w : v ≤ c+r) : s ≤ a+c+r := by omega

theorem robust (a c t s p : Nat) (n : 57 ≤ s)
    (g : s ≤ a+c+t)
    (v : s ≤ 60 → 18*t ≤ 10*p)
    (y : s ≤ 122 → 16*t ≤ 10*p)
    (z : 8*t ≤ 10*p) :
    10*p ≥ min (18*(57-(a+c))) (16*(61-(a+c))) := by omega

theorem four (a c p : Nat) (a4 : a ≤ 4) (c1 : c ≤ 1)
    (h : 10*p ≥ min (18*(57-(a+c))) (16*(61-(a+c)))) :
    90 ≤ p := by omega

theorem six (a c p : Nat) (a6 : a ≤ 6) (c2 : c ≤ 2)
    (h : 10*p ≥ min (18*(57-(a+c))) (16*(61-(a+c)))) :
    85 ≤ p := by omega
theorem fluxPrice (l n m : Nat) (inc : l + 2*n ≤ 2*m) :
    (l = 0 → n ≤ m) ∧ (l > 0 → n+1 ≤ m) := by omega
#print axioms fluxPrice
#print axioms localFaces
#print axioms partnerDegree
#print axioms centers
#print axioms available
#print axioms robust
#print axioms four
#print axioms six
end S657
