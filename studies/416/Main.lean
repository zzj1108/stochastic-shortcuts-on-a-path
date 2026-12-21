import Std
namespace Study416

theorem transfer (a b w D E : Nat) (h : a = w) (k : b = w)
    (i : D = 3*a) (j : E = 3*b) : D = E := by omega

theorem columns (c W s : Nat) (lo : 6 ≤ c) (no : c ≠ 6)
    (a : 3*c ≤ W) (b : W ≤ 4*c) (u : c = 7 → 6*s = W)
    (m : s = 4 → W < 4*c → False) : 8 ≤ c := by
  by_cases e : c = 7
  · have v := u e
    exact False.elim (m (by omega) (by omega))
  · omega

theorem narrow (c W s : Nat) (a : 8 ≤ c) (b : 3*c ≤ W)
    (lo : 6*s ≤ W) (hi : c ≤ 9 → W ≤ 8*s)
    (m : s = 4 → W < 4*c → False) : W = 24 ∨ 30 ≤ W := by
  by_cases e : W < 30
  · have v := hi (by omega)
    by_cases f : s = 4
    · exact False.elim (m f (by omega))
    · omega
  · omega

theorem star (W D n : Nat) (a : W = 24 ∨ 30 ≤ W) (b : D = 3*W)
    (c : W = 24 → 5 ≤ n) (d : n ≤ 3) : 90 ≤ D := by omega

-- audit
#print axioms transfer
#print axioms columns
#print axioms narrow
#print axioms star
end Study416
