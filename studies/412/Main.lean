import Std
namespace Study412

theorem area (r c D : Nat) (a : 18*r ≤ 2*D) (b : 18*c ≤ 2*D)
    (h : D < 72) : r ≤ 7 ∧ c ≤ 7 := by omega

theorem forceSix (b k : Nat) (a : b = 2*k) (h : 6 ≤ b) (u : b ≤ 7) : b = 6 := by omega

theorem capacity (s m : Nat) (a : 6*s ≤ 2*m) (h : 6*m < 72) : s ≤ 3 := by omega

theorem orders (r c m : Nat) (a : 6 ≤ r) (b : 6 ≤ c)
    (h : 3*r ≤ 2*m) (i : 3*c ≤ 2*m) (j : 2*m ≤ 3*r)
    (k : 6*m < 72) : r = 6 ∧ c = 6 ∧ 6*m = 54 := by omega

theorem regular (D s : Nat) (h : D = 18*s) (a : 3 ≤ s) (b : D < 72) :
    D = 54 ∧ s = 3 := by omega

-- audit
#print axioms area
#print axioms forceSix
#print axioms capacity
#print axioms orders
#print axioms regular
end Study412
