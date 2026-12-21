import Std
namespace Study415

theorem triangle {B : Type} (P : Nat → Nat → B → B)
    (adj : Nat × B → Nat × B → Prop)
    (i j k : Nat) (a : B)
    (ij : adj (i,a) (j,P i j a))
    (jk : adj (j,P i j a) (k,P j k (P i j a)))
    (ik : adj (i,a) (k,P i k a))
    (free : ∀ x y z, adj x y → adj y z → adj x z → False) :
    P j k (P i j a) ≠ P i k a := by
  intro e
  rw [e] at jk
  exact free _ _ _ ij jk ik

theorem symmetry : 18 * 24 = 108 * 2 * 2 := by decide

theorem impossible (s : Nat) (lo : 3 ≤ s) (hi : s ≤ 5)
    (cubic : s ≠ 3) (complete : s ≠ 5)
    (prefixCount : Nat) (empty : prefixCount = 0)
    (extend : s = 4 → 0 < prefixCount) : False := by omega

-- audit
#print axioms triangle
#print axioms symmetry
#print axioms impossible
end Study415
