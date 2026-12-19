import TripleMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
inductive Walk (S : Large G) : ℕ → Large G → Prop where
  | start : Walk S 0 S
  | step {n : ℕ} {A B : Large G} : Walk S n A → dist A B = 57 → Walk S (n+1) B
variable [Fintype V] [Nonempty V]
theorem reflect75 (h : Moore G 57) (R : Large G) (d : dist S T = 57) :
    (dist S R + dist T R) % 15 = 12 := by
  obtain ⟨l,a,b,c⟩ := census h R d
  omega

theorem parity75 (h : Moore G 57) {n : ℕ} (p : Walk S n T) (R : Large G) :
    (n%2=0 ∧ dist S R % 15 = dist T R % 15) ∨
    (n%2=1 ∧ (dist S R + dist T R)%15 = 12) := by
  induction p with
  | start => exact Or.inl ⟨rfl,rfl⟩
  | step _ e ih =>
    have := reflect75 h R e
    omega

theorem endpoint75 (h : Moore G 57) {n : ℕ} (p : Walk S n T) :
    dist S T % 15 = 12*(n%2) := by
  have a := parity75 h p T
  rw [self] at a
  omega

theorem color75 (h : Moore G 57) {n : ℕ} (p : Walk S n T) (e : dist T R = 57) :
    dist S T % 15 ≠ dist S R % 15 := by
  have a := endpoint75 h p
  have b := endpoint75 h (p.step e)
  omega

theorem closed75 (h : Moore G 57) {n : ℕ} (p : Walk S n S) : n%2=0 := by
  have a := endpoint75 h p
  rw [self] at a
  omega
#print axioms parity75
#print axioms endpoint75
#print axioms color75
#print axioms closed75
end Shortcuts.Horizon.Trade
