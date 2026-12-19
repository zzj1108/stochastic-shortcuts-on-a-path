import ReciprocityMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
variable {L : Finset (Large G)} {i j k u v w : V}
variable (h : Moore G 57) (s : Family97 C x L) (t : L.card = 57)
variable (b : B ∈ L) (g : Arm107 C x B A)
variable {H J K M : Large G} {p q r a c : V}
local notation "μ" => mate128 C x L
variable (J' : Completion175 C)
omit [Fintype V] [Nonempty V] in
theorem rows176 (m : x ∈ C.pts) (n : y ∈ C.pts) (e : x ≠ y) :
    (J'.graph.N x ∩ J'.graph.N y).card = 1 := by
  have u := J'.moore.unique x y e
  rw [routes,if_neg (fun a => J'.ind.away m a n),zero_add] at u
  exact u

omit [Fintype V] [Nonempty V] in
theorem inj176 : Set.InjOn J'.graph.N ↑C.pts := by
  intro x m y n a
  by_contra e
  have u := rows176 J' m n e
  rw [a,inter_self,J'.moore.deg] at u
  contradiction

include h in
theorem pure176 :
    (∀ x ∈ C.pts, ∃ y ∈ C.pts, J'.graph.N x = G.N y) ∨
    (∀ x ∈ C.pts, ∃ B : Large G, dist C B = 57 ∧ J'.graph.N x = add C B) := by
  by_cases a : ∃ x ∈ C.pts, ∃ y ∈ C.pts, J'.graph.N x = G.N y
  · obtain ⟨x,m,y,n,e⟩ := a
    left
    intro z p
    rcases classify175 h J' p with b|⟨B,_,k⟩
    · exact b
    have diff : x ≠ z := fun r => (separate174 h B n).1 (e.symm.trans (r.symm ▸ k))
    have u := rows176 J' m p diff
    rw [e,k] at u
    exact ((separate174 h B n).2 u).elim
  right
  intro x m
  exact (classify175 h J' m).resolve_left (fun u => a ⟨x,m,u⟩)
#print axioms rows176
#print axioms inj176
#print axioms pure176

end Shortcuts.Horizon.Trade
