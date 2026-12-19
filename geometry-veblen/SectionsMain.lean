import ExtremalMain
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
def line161 (C : Large G) (y : V) := G.N y ∩ C.pts
def meet161 (C : Large G) (y z : V) :=
  ∃ x ∈ C.pts, y ∈ G.N x ∧ z ∈ G.N x

include h in
theorem section161 (d : dist C B = 57) (o : y ∉ C.pts) :
    (line161 C y ∩ add B C).card = if y ∈ add C B then 8 else 1 := by
  have eq : line161 C y ∩ add B C = G.N y ∩ add B C := by
    ext; simp only [line161,add,mem_inter,mem_sdiff];tauto
  rw [eq]
  by_cases a : y ∈ B.pts
  · rw [if_pos (show y ∈ add C B from mem_sdiff.mpr ⟨a,o⟩)]
    have e : G.N y ∩ add B C = G.N y ∩ C.pts := by
      ext i
      simp only [mem_inter,add,mem_sdiff]
      have u := B.ind.away (x := i) a
      tauto
    rw [e,h.coclique400 C.ind C.sz y o]
  rw [if_neg (fun i : y ∈ add C B => a (mem_sdiff.mp i).1)]
  have k := perfect h ((sym B C).trans d) a
  rw [if_neg o,add_zero] at k
  exact k

include h in
theorem contained161 (d : dist C B = 57) (o : y ∉ C.pts) :
    line161 C y ⊆ add B C ↔ y ∈ add C B := by
  constructor
  · intro sub
    have e := section161 h d o
    rw [inter_eq_left.mpr sub, line161,h.coclique400 C.ind C.sz y o] at e
    split at e
    · assumption
    contradiction
  intro a i m
  exact mem_sdiff.mpr ⟨(mem_inter.mp m).2,B.ind.away (mem_sdiff.mp a).1 (mem_inter.mp m).1⟩
#print axioms section161
#print axioms contained161

end Shortcuts.Horizon.Trade
