import Std
namespace Study534

theorem center (m : Nat) (h : m≤108) : 218*m≤8*2970 := by omega
theorem excess (z b : Int) (a : b≤8*2970) (p : 8≤z) :
    (2970*(z-8))*(2970*(z-8))≤(2970*z-b)*(2970*z-b) := by
  have g : 0≤2970*(z-8) := by omega
  have h : 2970*(z-8)≤2970*z-b := by omega
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_left h g)
    (Int.mul_le_mul_of_nonneg_right h (by omega))
theorem peel (m k : Nat) (p : m=54*k) (b : m≤108) :
    (m=0 ∧ k=0) ∨ (m=54 ∧ k=1) ∨ (m=108 ∧ k=2) := by omega
theorem count : 275*(274-54*4)=2*7975 := by decide

-- audit
#print axioms center
#print axioms excess
#print axioms peel
#print axioms count
end Study534
