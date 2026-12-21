import Std
namespace Study436

theorem row (a b z : Nat) (h : a+b+z=7) (w : 2*a+3*b=18)
    (p : 1≤a) : a=3 ∧ z=0 := by omega
theorem degree (D s : Nat) (a : 18*s≤D) (b : D<72) : s≤3 := by omega
theorem bound (D Z m t : Nat) (a : 6≤m) (b : 18*m≤2*D+Z)
    (x : m=6 → D=36 ∧ Z=36 ∨ 72≤D)
    (y : m=7 → D=6*t) (c : m=7 → D<72 → D≤63)
    (d : m=7 → D=60 → 15≤Z) : 72≤D+Z := by
  by_cases u : m=6
  · have := x u
    omega
  by_cases v : m=7
  · have := y v
    by_cases w : D<72
    · have := c v w
      by_cases e : D=60
      · have := d v e
        omega
      · omega
    · omega
  · omega

-- audit
#print axioms row
#print axioms degree
#print axioms bound
end Study436
