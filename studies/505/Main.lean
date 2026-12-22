import Std
namespace Study505

theorem conflict (p q d a b t : Nat) (x : p+q+d=162)
    (f : p≤a+36) (g : q≤b+36) (h : p+b≤70)
    (u : 163*d+13*(a+b)≤t) (r : t≤9166) : False := by omega
theorem spread (a b c : Nat) (n : a+b+c=163) (x : a≤55) (y : b≤55) (z : c≤55) :
    53≤a ∧ 53≤b ∧ 53≤c := by omega
theorem clash (a b : Nat) (x : 51≤a) (y : 51≤b) : 69<a+b := by omega

-- audit
#print axioms conflict
#print axioms spread
#print axioms clash
end Study505
