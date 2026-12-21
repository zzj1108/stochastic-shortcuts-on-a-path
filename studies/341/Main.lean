import Std
namespace Study341
theorem forcePairing {X Y : Type} (M : X → Y) (adj : Y → X)
    (R inv : Y → Y) (factor : ∀ y, R y = M (adj y))
    (right : ∀ y, R (inv y) = y)
    (inj : ∀ x y, M x = M y → x = y) (x : X) :
    adj (inv (M x)) = x := by
  apply inj
  rw [← factor, right]

theorem orthogonal {Y : Type} {F : Type} [OfNat F 1] [OfNat F 0] (M : (Fin 9 → F) → Y)
    (adj : Y → (Fin 9 → F)) (R inv : Y → Y)
    (factor : ∀ y, R y = M (adj y)) (right : ∀ y, R (inv y) = y)
    (inj : ∀ x y, M x = M y → x = y) (i j : Fin 9) :
    adj (inv (M (fun k => if i = k then 1 else 0))) j =
      if i = j then 1 else 0 := by
  rw [forcePairing M adj R inv factor right inj]

theorem rangeEight (d : Nat) (contains : 8 ≤ d) (loss : 2*d ≤ 8+9) :
    d = 8 := by omega

theorem coverThree (a b c : Nat) (bc : b ≠ c)
    (least : a ≤ b ∧ a ≤ c) :
    (a ≤ b ∧ b < c) ∨ (a ≤ c ∧ c < b) := by omega

theorem tripleCount : 460947+249134+182976=893057 ∧ 318+232+256=806 :=
  by decide
#print axioms forcePairing
#print axioms orthogonal
#print axioms rangeEight
#print axioms coverThree
#print axioms tripleCount
end Study341
