import Std
namespace Study404

theorem product (u v : Int) (a : u=1 ∨ u= -1) (b : v=1 ∨ v= -1) :
    u*v=1 ∨ u*v= -1 := by
  rcases a with rfl|rfl <;> rcases b with rfl|rfl <;> decide
theorem scale (r c d : Nat) (a : 4≤r) (b : 4≤c) (x : 4*r≤d)
    (y : 4*c≤d) (ar : r=4 → 6≤c) (ac : c=4 → 6≤r)
    (five : r=5 → c=5 → False) : 24≤d := by
  by_cases h : r=5 ∧ c=5
  · exact (five h.1 h.2).elim
  · omega
theorem orbit (m : Nat) (_h : m=3 ∨ m=4) :
    (m%m=0) ∧ (∀ k, 0<k → k<m → k%m≠0) := by
  exact ⟨Nat.mod_self _,fun k p q => by rw [Nat.mod_eq_of_lt q]; omega⟩
theorem equality (r c : Nat) (a : 6≤r) (b : 6≤c) (x : 4*r≤24)
    (y : 4*c≤24) : r=6 ∧ c=6 := by omega

-- audit
#print axioms product
#print axioms scale
#print axioms orbit
#print axioms equality
end Study404
