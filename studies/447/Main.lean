import Std
namespace Study447

theorem cover (b r : Nat) (h : 4*b+r=54) (a : r=0 ∨ 4≤r) :
    b≤12 ∧ (b=12 → r=6) := by omega
theorem piece : ∀ b j : Fin 13, 2*j.val*b.val ≤ j.val*(j.val+1)+b.val*(b.val-1) := by decide
theorem moment (P H A j : Nat) (a : 2*j*(525*H) ≤ j*(j+1)*P+2*A) :
    1050*j*H ≤ j*(j+1)*P+2*A := by
  rw [← Nat.mul_assoc, Nat.mul_right_comm 2 j 525] at a
  exact a
theorem account (P H d : Nat) (a : 12*P=525*H+d) : 175*H≤4*P := by omega

-- audit
#print axioms cover
#print axioms piece
#print axioms moment
#print axioms account
end Study447
