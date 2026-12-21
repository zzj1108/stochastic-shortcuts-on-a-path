import Std
namespace Study413

theorem sameDirection (a b c : Bool) : a = b ∨ a = c ∨ b = c := by
  cases a <;> cases b <;> cases c <;> decide

theorem collision (a b c : Fin 3) (x : a ≠ 0) (y : b ≠ 0) (z : c ≠ 0) :
    a = b ∨ a = c ∨ b = c := by omega

theorem twoPaths {V : Type} (adj : V → V → Prop)
    (unique : ∀ x y u v, x ≠ y → adj x u → adj y u → adj x v → adj y v → u = v)
    (x y u v : V) (n : x ≠ y) (d : u ≠ v)
    (a : adj x u) (b : adj y u) (c : adj x v) (e : adj y v) : False :=
  d (unique x y u v n a b c e)

theorem gap (D p : Nat) (h : D + 2*p = 86240)
    (a : 0 < D → D < 72 → D = 54) (b : D ≠ 54) :
    (D = 0 ∧ p = 43120) ∨ (72 ≤ D ∧ p ≤ 43084) := by omega

-- audit
#print axioms sameDirection
#print axioms collision
#print axioms twoPaths
#print axioms gap
end Study413
