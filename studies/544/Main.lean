import Std
namespace Study544

theorem support (w : Nat) (p : w=2) (h : w=0 ∨ 4≤w) : False := by omega
theorem count (s p m : Nat) (h : s*p=55) (e : s*m=55) (a : 0<s) :
    m=p := Nat.eq_of_mul_eq_mul_left a (e.trans h.symm)
theorem five (a b c : Nat) (x : a+b+c≤5) (l : 0<a) (p : 0<b) (r : 0<c) :
    a≤3 ∧ b≤3 ∧ c≤3 := by omega

-- audit
#print axioms support
#print axioms count
#print axioms five
end Study544
