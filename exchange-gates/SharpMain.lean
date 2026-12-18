import ControlMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
inductive Reduced (R : Large G) : ℕ → Large G → Large G → Prop where
  | first {B : Large G} : dist R B = 57 → Reduced R 1 R B
  | more {n : ℕ} {A B C : Large G} : Reduced R n A B →
      dist B C = 57 → A ≠ C → Reduced R (n+1) B C

variable [Fintype V] [Nonempty V]
theorem profile79 (h : Moore G 57) {n : ℕ} (w : Reduced R n S T) :
    dist S T = 57 ∧ 31 ≤ cross T S R ∧
    ((n=1 ∧ S=R ∧ dist T R=57) ∨ (n=2 ∧ dist T R=105) ∨
    (n=3 ∧ dist T R=147) ∨ (n=4 ∧ dist T R=180) ∨ (n=5 ∧ dist T R=207)) := by
  induction w with
  | @first B e =>
    have t : cross B R R = 57 := by
      unfold cross
      rw [inter_eq_right.mpr (show add B R ⊆ R.pts from sdiff_subset)]
      exact (sym B R).trans e
    exact ⟨e,by omega,Or.inl ⟨rfl,rfl,(sym B R).trans e⟩⟩
  | @more m A B C _ e ne ih =>
    obtain ⟨a,l,c⟩ := ih
    have rev := (sym B A).trans a
    have q := matching76 h R rev e ne
    refine ⟨e,?_⟩
    rcases c with ⟨i,r,d⟩|⟨i,d⟩|⟨i,d⟩|⟨i,d⟩|⟨i,d⟩
    · have z := wedge h e d (fun f => ne (r.trans f.symm))
      rw [i]
      exact ⟨by omega,Or.inr (Or.inl ⟨rfl,z.1⟩)⟩
    · have := row105 h e d
      omega
    · have := row147 h e d
      omega
    · have := row180 h e d
      omega
    · have := row207 h e d
      omega

theorem forest79 (h : Moore G 57) {n : ℕ} (w : Reduced R n S T) :
    n ≤ 5 ∧ R ≠ T := by
  have a := (profile79 h w).2.2
  refine ⟨by omega,?_⟩
  intro p
  rw [p,self] at a
  omega
#print axioms profile79
#print axioms forest79
end Shortcuts.Horizon.Trade
