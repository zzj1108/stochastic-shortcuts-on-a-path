import BinaryProbability
set_option autoImplicit false
namespace Shortcuts.BinaryProbability
def rationalDigits (p q : Nat) (k : Nat) :=
  decide (2*((2^k*p)/q)<(2^(k+1)*p)/q)

/-- The binary expansion computed by long division represents p/q. -/
theorem rational_prefix (p q : Nat) (proper : p<q) (k : Nat) :
    digitsValue (rationalDigits p q) k=2^k*p/q := by
  induction k with
  | zero => simp [digitsValue,Nat.div_eq_of_lt proper]
  | succ k ih =>
    let x:=2^k*p
    let v:=x/q
    have qpos : 0<q := by omega
    have lo : v*q≤x := Nat.div_mul_le_self x q
    have hi : x<(v+1)*q := (Nat.div_lt_iff_lt_mul qpos).mp (Nat.lt_succ_self v)
    have a : 2*v≤2*x/q := (Nat.le_div_iff_mul_le qpos).mpr (by
      rw [Nat.mul_assoc];exact Nat.mul_le_mul_left 2 lo)
    have b : 2*x/q<2*v+2 := (Nat.div_lt_iff_lt_mul qpos).mpr (by
      rw [show 2*v+2=2*(v+1) by omega,Nat.mul_assoc];exact Nat.mul_lt_mul_of_pos_left hi (by decide))
    have eq : 2^(k+1)*p=2*x := by dsimp [x];rw [Nat.pow_succ];ac_rfl
    rw [digitsValue,ih,eq];unfold rationalDigits;rw [eq]
    change 2*v+(if decide (2*v<2*x/q) then 1 else 0)=2*x/q
    by_cases step : 2*v<2*x/q <;> simp [step] <;> omega

theorem threshold_has_expansion (L H : Nat) (positive : 0<H) : At (rationalDigits L (L+H)) L H := by
  have pr : L<L+H := by omega
  have den : 0<L+H := by omega
  constructor <;> intro k <;> rw [rational_prefix L (L+H) pr k]
  · exact Nat.div_mul_le_self _ _
  · exact Nat.le_of_lt ((Nat.div_lt_iff_lt_mul den).mp (Nat.lt_succ_self _))

#print axioms rational_prefix
#print axioms threshold_has_expansion
end Shortcuts.BinaryProbability
