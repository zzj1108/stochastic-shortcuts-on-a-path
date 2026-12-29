import Std
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 8000
namespace S747
theorem endgame (u l g m : Nat) (lo : 102 ≤ u) (cost : 10*u ≤ 1250+6*l)
    (cap : 680*u+9024*g ≤ 3*(u*u)+37500+17*m+460*l)
    (q : 29*u+29*m ≤ 3750+28*l)
    (a : 0 < l → 2 ≤ g ∧ l+114 ≤ u) : False := by
  by_cases t : 0 < l
  · obtain ⟨_,_⟩ := a t
    have h := Nat.mul_le_mul_left u (show u ≤ 141 by omega)
    omega
  · have h := Nat.mul_le_mul_right (u-102) (show u ≤ 125 by omega)
    rw [Nat.mul_sub, Nat.mul_sub] at h
    omega
#print axioms endgame
end S747
