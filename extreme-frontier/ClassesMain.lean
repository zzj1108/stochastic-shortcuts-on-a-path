import ExteriorMain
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

def cls103 (C : Large G) (x y : V) := (G.N y ∩ C.pts).erase x
omit [Fintype V] [Nonempty V] in
theorem data103 (a : u ∈ cls103 C x y) : u ≠ x ∧ u ∈ G.N y ∧ u ∈ C.pts :=
  ⟨(mem_erase.mp a).1,mem_inter.mp (mem_erase.mp a).2⟩
include h s in
theorem size103 (p : y ∈ G.N x) : (cls103 C x y).card = 7 := by
  rw [cls103,card_erase_of_mem (mem_inter.mpr ⟨G.sym p,s.mem⟩),
    h.coclique400 C.ind C.sz y (C.ind.away s.mem p)]
include h s in
omit [Fintype V] [Nonempty V] in
theorem class103 (a : u ∈ C.pts) (n : u ≠ x) :
    ∃! y, y ∈ G.N x ∧ u ∈ cls103 C x y := by
  obtain ⟨y,p,q⟩ := h.via n.symm (fun e => C.ind.away s.mem e a)
  exact ⟨y,⟨p,mem_erase.mpr ⟨n,mem_inter.mpr ⟨G.sym q,a⟩⟩⟩,
    fun _ j => h.only n.symm j.1 (G.sym (data103 j.2).2.1) p q⟩
include h s in
theorem del103 (b : B ∈ L) (p : y ∈ G.N x) (a : u ∈ cls103 C x y) :
    u ∉ B.pts ↔ y ∈ B.pts := by
  obtain ⟨n,q,r⟩ := data103 a
  refine ⟨fun o => ?_,fun e => B.ind.away e q⟩
  exact (mem_sdiff.mp (forced81 h ((sym B C).trans (s.tight B b))
    (mem_sdiff.mpr ⟨r,o⟩) (mem_sdiff.mpr ⟨s.mem,s.out B b⟩) n (G.sym q) p)).1
include h s t in
theorem freq103 (a : u ∈ C.pts) (n : u ≠ x) :
    (L.filter fun B => u ∉ B.pts).card = 8 := by
  obtain ⟨y,⟨p,q⟩,_⟩ := class103 h s a n
  rw [filter_congr (fun _ b => del103 h s b p q)]
  exact pencil101 h s t p
#print axioms size103
#print axioms class103
#print axioms del103
#print axioms freq103

end Shortcuts.Horizon.Trade
