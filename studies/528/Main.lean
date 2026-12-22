import Std
namespace Study528

theorem widths (q u : Nat) (h : 5≤u) (b : u ∣ 15)
    (p : u*u=4*q+1) : q=6 ∨ q=56 := by
  have m : u≤15 := Nat.le_of_dvd (by decide) b
  have k : ∀ a : Fin 16, 5≤a.val → a.val ∣ 15 → a.val=5 ∨ a.val=15 := by decide
  have t : u=5 ∨ u=15 := k ⟨u,by omega⟩ h b
  rcases t with t|t <;> subst u <;> omega
theorem rad (q : Int) (h : 5≤q) :
    625*(4*q+1)≤576*(q*q) := by
  have p := Int.mul_le_mul_of_nonneg_right h (show 0≤q by omega)
  omega
theorem margin (q : Int) (h : 6≤q) : 80<4*(4*q-1) ∧ 250<100*(q*q) := by
  have p := Int.mul_le_mul_of_nonneg_right h (show 0≤q by omega)
  omega

-- audit
#print axioms widths
#print axioms rad
#print axioms margin
end Study528
