import Std
namespace Study448

theorem exact (missing repeated : Nat) (a : 2970+missing=55*54+repeated)
    (b : repeated=0) : missing=0 := by omega
theorem moments (d u v w : Nat) (a : u=5*(54*d))
    (b : v=5*4*(d*(d-1))) (c : w=5*4*d) :
    u=270*d ∧ v=20*(d*(d-1)) ∧ w=20*d := by omega
theorem aggregate (l : List Nat) (a : l.all (fun x => x≤5) = true) :
    (l.map (fun x => x*(x-1))).sum ≤ 4*l.sum := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp at a
    have u := Nat.mul_le_mul_left x (show x-1≤4 by omega)
    rw [Nat.mul_comm x 4] at u
    have h := ih (by simpa using a.2)
    simp only [List.map_cons,List.sum_cons,Nat.mul_add]
    omega

-- audit
#print axioms exact
#print axioms moments
#print axioms aggregate
end Study448
