import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S817
theorem triangle : ∀ i j : Fin 4, i.val+j.val ≤ 3 →
    i.val*j.val ≤ 2 := by decide +kernel
theorem cap (t k P m J : Nat) (a : 58 ≤ k) (b : t*k ≤ 2*J+m)
    (c : J+10*(t+k) ≤ 10*(P+m)) : 78*t+1160 ≤ 20*(P+m)+m := by
  have h := Nat.mul_le_mul_left t a
  rw [Nat.mul_comm t 58] at h
  omega
#print axioms triangle
#print axioms cap
end S817
