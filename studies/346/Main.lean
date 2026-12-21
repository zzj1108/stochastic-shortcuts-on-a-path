import Std
namespace Study346
theorem cell {A : Type} (covers : A → Prop) (permits : A → Prop)
    (choice : ∃ x, permits x ∧ covers x)
    (empty : ∀ x, permits x → ¬ covers x) : False := by
  obtain ⟨x, hx, h⟩ := choice
  exact empty x hx h

theorem conflict {A B : Type} (p q : A → B) (x : A)
    (sharp : ∀ z, p z ≠ q z) (bad : p x = q x) : False :=
  sharp x bad

theorem uniqueBucket (a b c d e : Nat) (n : a+b+c+d+e=9)
    (ha : a ≤ 2) (hb : b ≤ 2) (hc : c ≤ 2) (hd : d ≤ 2) (he : e ≤ 2) :
    (a=1 ∧ b=2 ∧ c=2 ∧ d=2 ∧ e=2) ∨
    (b=1 ∧ a=2 ∧ c=2 ∧ d=2 ∧ e=2) ∨
    (c=1 ∧ a=2 ∧ b=2 ∧ d=2 ∧ e=2) ∨
    (d=1 ∧ a=2 ∧ b=2 ∧ c=2 ∧ e=2) ∨
    (e=1 ∧ a=2 ∧ b=2 ∧ c=2 ∧ d=2) := by omega

theorem noZeroProjection (w a b c d e : Nat)
    (n : w+a+b+c+d+e=9) (h : 0 < w)
    (ha : a+w ≤ 2) (hb : b+w ≤ 2) (hc : c+w ≤ 2)
    (hd : d+w ≤ 2) (he : e+w ≤ 2) : False := by omega

theorem blocks (r : Nat) (h : 3*r = 11*10/2) : False := by omega

theorem ranks (d h : Nat) (lo : 6 ≤ d) (iso : 2*d ≤ h) (len : h = 16) :
    d=6 ∨ d=7 ∨ d=8 := by omega
theorem wordBound (w z k : Nat) (len : w+z=16)
    (even : w=2*k) (zeros : z ≤ 11) : 6 ≤ w := by omega
#print axioms cell
#print axioms conflict
#print axioms uniqueBucket
#print axioms noZeroProjection
#print axioms blocks
#print axioms ranks
#print axioms wordBound
end Study346
