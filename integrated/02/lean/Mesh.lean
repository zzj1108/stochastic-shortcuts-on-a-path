import Std
set_option autoImplicit false
namespace PathMesh

-- Inputs count unordered pairs, nonedges after augmentation, and
-- distinct pairs joined in two steps, respectively.
theorem budget (n m h gain missing two far : Int)
    (h₁ : missing = m - 3) (h₂ : two ≤ n + 13)
    (h₃ : missing ≤ two + far) (h₄ : 0 ≤ far)
    (h₅ : gain + missing + far ≤ h) :
    gain ≤ h - (m - 3) - max 0 (m - 3 - (n + 13)) := by
  omega

theorem no_tight (b z : Int) : z*z ≠ 12*b - 7 := by
  intro h
  have hm : z*z % 3 = 2 := by omega
  rw [Int.mul_emod] at hm
  have cases : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
  rcases cases with e|e|e <;> rw [e] at hm <;> revert hm <;> decide

theorem strict_gap (b s t u v w y disc z : Int)
    (a : s ≤ t) (a' : 0 ≤ v) (c : w ≤ 3*y)
    (d : u ≤ b) (e : y < u) (g : 1 ≤ disc)
    (r : z*z = disc + 4*((s-t+u)-(v-w+y))*(u-y)) :
    (s-t+u)-(v-w+y) < 3*b - 2 ∨ 1 < disc := by
  by_cases h : (s-t+u)-(v-w+y) < 3*b - 2
  · exact .inl h
  right
  apply Classical.byContradiction
  intro h'
  have c1 : u-y = 1 := by omega
  have c2 : (s-t+u)-(v-w+y) = 3*b - 2 := by omega
  rw [c1,c2] at r
  exact no_tight b z (by omega)
#print axioms budget
#print axioms no_tight
#print axioms strict_gap
end PathMesh
