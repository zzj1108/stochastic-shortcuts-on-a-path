import Std
namespace Study396

set_option exponentiation.threshold 40000
def ball : Nat → Nat → Nat
  | 0, _ => 1
  | _+1, 0 => 1
  | d+1, r+1 => ball d (r+1)+ball d r

theorem volume (k d r : Nat) (pos : 0<k) : ball d r * k^d ≤ k^r*(k+1)^d := by
  induction d generalizing r with
  | zero => simp [ball]; exact Nat.pow_pos pos
  | succ d ih =>
    cases r with
    | zero =>
      simp only [ball,Nat.one_mul,Nat.pow_zero]
      exact Nat.pow_le_pow_left (by omega) _
    | succ r =>
      have h := Nat.add_le_add (Nat.mul_le_mul_right k (ih (r+1)))
        (Nat.mul_le_mul_right k (ih r))
      rw [← Nat.add_mul,← Nat.add_mul] at h
      simp only [ball,Nat.pow_succ,Nat.mul_add,Nat.add_mul,Nat.mul_one,Nat.one_mul,
        Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm] at h ⊢
      exact h

theorem powers : 6^10000 < 2^25850 ∧ 7^10000 < 2^2224*6^10000 := by decide +kernel
theorem budget : 57≤2^6 ∧ (984736+6+235)*10000+25850*368800<7776*2492703 := by decide

theorem pivot (errors least : Nat) (bound : errors≤7007200)
    (occ : 57*least≤3*errors) : least≤368800 := by omega

-- audit
#print axioms volume
#print axioms powers
#print axioms budget
#print axioms pivot
end Study396
