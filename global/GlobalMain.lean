import Order40
import Global26
import Sharp
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section

namespace Packed
/-- Return followed by a further, permanent loss. -/
theorem bounded_return :
    optimal 26 V8 (3/5) ∧ ¬optimal 26 V8 (3/4) ∧ optimal 26 V8 (12/13) ∧
      ∀ p : ℝ, 19/20≤p → p<1 → ¬optimal 26 V8 p := by
  obtain ⟨x,_,y,z,t⟩ := transition
  refine ⟨x,y,z,?_⟩
  intro p h k w
  rcases lt_or_eq_of_le h with l|l
  · obtain ⟨_,_,_,_,_,_,_,_,b,_,_⟩ := brackets
    have lb : 0<p := by linarith only [h]
    have s := ((windows lb k).1.mp w).2.1
    have m := rising l k
    apply t
    rw [(windows (by norm_num) (by norm_num)).1,show odds (19/20)=19 by norm_num [odds]]
    have q := middle.2.2.2
    have left := brackets.2.2.2.2.2.2.2.1.2
    rw [show odds (19/20)=19 by norm_num [odds]] at m
    exact ⟨by linarith only [left],(m.trans_le s).le,Or.inr (by linarith only [q])⟩
  · exact t (l.symm ▸ w)

#print axioms bounded_return
end Packed

namespace Reentry
theorem uniform_and_sharp :
    (∀ (H D : ℕ) (F : Profile → Prop) (v : Profile) (x z : ℝ), 1≤H → 3*H-2≤D →
      (∀ w, F w → Sharp.game H w) → 0<x → z<1 → Best F v x → Best F v z →
      (hole F v x z ↔ ¬goodGrid F v x z D)) ∧
    (∀ N : ℕ, ∃ h : ℕ, N<h ∧ ∃ (F : Profile → Prop) (v : Profile) (x z : ℝ),
      (∀ w, F w → Sharp.game h w) ∧ 0<x ∧ x<z ∧ z<1 ∧ Best F v x ∧ Best F v z ∧
      goodGrid F v x z (3*h-3) ∧ hole F v x z) := by
  exact ⟨fun _ _ _ _ _ _ h d w => mesh_test (fun v a=>Sharp.valid (w v a)) h d,Sharp.sharp⟩

#print axioms uniform_and_sharp
#print axioms path_mesh
end Reentry
