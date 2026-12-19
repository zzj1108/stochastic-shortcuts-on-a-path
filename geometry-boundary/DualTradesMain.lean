import DualMooreMain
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
include h in
theorem overlap174 (B : Large G) (m : x ∈ C.pts) :
    (G.N x ∩ add C B).card = if x ∈ add B C then 8 else 0 :=
  hits_inside h C.ind B.ind B.sz m

include h in
theorem separate174 (B : Large G) (m : x ∈ C.pts) :
    G.N x ≠ add C B ∧ (G.N x ∩ add C B).card ≠ 1 := by
  have a := overlap174 h B m
  constructor
  · intro eq
    rw [←eq,inter_self,h.deg] at a
    split at a <;> contradiction
  rw [a]
  split <;> decide

include h in
theorem unique174 (b : dist C B = 57) (d : dist C D = 57) (e : add C B = add C D) :
    B = D := by
  by_contra n
  have u := single84 h ((sym B C).trans b) d n
  have a : pin B C D = add C B := by
    unfold pin
    rw [←e,inter_eq_right.mpr (show add C B ⊆ B.pts from sdiff_subset)]
  rw [a,show (add C B).card = 57 from b] at u
  contradiction
#print axioms overlap174
#print axioms separate174
#print axioms unique174

end Shortcuts.Horizon.Trade
