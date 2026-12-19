import ReverseGraphMain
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
variable (F' : Frame169 C)
include h in
theorem regular171 (x : V) : ((dual170 F').N x).card = 57 := by
  by_cases m : x ∈ C.pts
  · rw [center170 F' m]
    exact F'.tight x m
  rw [outer170 F' m,card_union_of_disjoint (disjoint_left.mpr
    (fun _ a b => (mem_sdiff.mp a).2 (mem_filter.mp b).1)),(ranks169 h F').2 x m]
  have e := card_sdiff_add_card_inter (G.N x) C.pts
  rw [h.deg,h.coclique400 C.ind C.sz x m] at e
  omega

include h in
theorem spread171 (o : y ∉ C.pts) (m : x ∈ C.pts) :
    ∃! z, z ∈ family G C.pts y ∧ z ∈ add C (F'.plane x) := by
  let B := F'.plane x
  have d := F'.tight x m
  by_cases a : y ∈ B.pts
  · refine ⟨y,⟨mem_insert_self _ _,mem_sdiff.mpr ⟨a,o⟩⟩,?_⟩
    rintro z ⟨i,j⟩
    exact ((mem_family o).mp i).2.resolve_right (fun u => B.ind.away a u (mem_sdiff.mp j).1)
  have u := perfect h d o
  rw [if_neg (show y ∉ (F'.plane x).pts from a),add_zero] at u
  obtain ⟨z,k⟩ := card_eq_one.mp u
  have t := mem_inter.mp (k.symm ▸ (mem_singleton_self z) : z ∈ G.N y ∩ add C (F'.plane x))
  refine ⟨z,⟨(mem_family o).mpr ⟨(mem_sdiff.mp t.2).2,.inr t.1⟩,t.2⟩,?_⟩
  rintro i ⟨g,l⟩
  have v := ((mem_family o).mp g).2.resolve_left (fun e => a (e ▸ (mem_sdiff.mp l).1))
  exact mem_singleton.mp (k ▸ (mem_inter.mpr ⟨v,l⟩ : i ∈ G.N y ∩ add C (F'.plane x)))
#print axioms regular171
#print axioms spread171

end Shortcuts.Horizon.Trade
