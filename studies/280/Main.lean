import Std
set_option autoImplicit false
namespace Concentration

theorem integerMoment (i : Nat) : 4*i ≤ i*(i-1)+6 := by
  cases i with
  | zero => decide
  | succ i =>
    cases i with
    | zero => decide
    | succ i =>
      cases i with
      | zero => decide
      | succ i =>
        simp only [Nat.succ_sub_one, Nat.succ_eq_add_one]
        simp only [Nat.add_mul, Nat.mul_add]
        omega

theorem fourteen (e : Nat) (moment : 4*(14*8) ≤ 14*13+6*e) : e ≥ 45 := by omega

theorem graphBound (e threshold : Nat) (small : threshold ≤ 45)
    (cases : 45 ≤ e ∨ threshold ≤ e) : threshold ≤ e := by omega

theorem saturation (k p q : Nat) (hi : p ≤ 21) (other : q ≤ 18*k)
    (count : k ≤ 6) (cover : p+q=129) :
    p=21 ∧ q=108 ∧ k=6 := by omega

theorem member (r s : Nat) (one : r ≤ 18) (rest : s ≤ 5*18)
    (total : r+s=108) : r=18 := by omega

theorem single (e a b : Nat) (low : e≤39) (range : a≤6)
    (dead : b≥7*(7-a)) (cs : 64*b≤e*(7+b)) : a=6 := by
  have h := Nat.mul_le_mul_right (7+b) low
  omega

theorem separate {A B : Type} (ray : A → B) (label : B → A)
    (fixed : ∀ i, label (ray i) = i) : ∀ i j, ray i = ray j → i = j := by
  intro i j h
  exact (fixed i).symm.trans ((congrArg label h).trans (fixed j))

#print axioms integerMoment
#print axioms fourteen
#print axioms graphBound
#print axioms saturation
#print axioms member
#print axioms single
#print axioms separate
end Concentration
