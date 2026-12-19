import DualDegreeMain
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
theorem common172 (o : y ∉ C.pts) (p : z ∉ C.pts) (n : y ≠ z) :
    ((dual170 F').N y ∩ (dual170 F').N z ∩ C.pts).card =
    (G.N y ∩ G.N z ∩ C.pts).card := by
  obtain ⟨f,sz⟩ := exhaust169 h F'.plane F'.tight F'.inj
  let R := (dual170 F').N y ∩ (dual170 F').N z ∩ C.pts
  let S := G.N y ∩ G.N z ∩ C.pts
  have info (i : V) : i ∈ R ↔ i ∈ C.pts ∧ y ∈ add C (F'.plane i) ∧ z ∈ add C (F'.plane i) := by
    simp only [R,outer170 F' o,outer170 F' p,mem_inter,mem_union,mem_filter,mem_sdiff]
    tauto
  have one : S.card ≤ 1 := by
    apply card_le_one.mpr
    intro a b c d
    obtain ⟨i,j⟩ := mem_inter.mp (mem_inter.mp b).1
    obtain ⟨k,l⟩ := mem_inter.mp (mem_inter.mp d).1
    exact h.only n i j k l
  by_cases e : S.Nonempty
  · obtain ⟨x,m⟩ := e
    obtain ⟨a,b⟩ := mem_inter.mp m
    obtain ⟨u,v⟩ := mem_inter.mp a
    obtain ⟨B,⟨j,k,l⟩,un⟩ := plane154 h f sz b (G.sym u) (G.sym v) n
    obtain ⟨i,t,rfl⟩ := mem_image.mp j
    have eq : R = {i} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨(info i).mpr ⟨t,k,l⟩,?_⟩
      intro r w
      obtain ⟨g,c,d⟩ := (info r).mp w
      exact F'.inj g t (un _ ⟨mem_image_of_mem _ g,c,d⟩)
    have := card_pos.mpr (show S.Nonempty from ⟨x,m⟩)
    change R.card = S.card
    rw [eq,card_singleton]
    omega
  have all : R = ∅ := by
    ext i
    simp only [not_mem_empty,iff_false]
    intro m
    obtain ⟨g,a,b⟩ := (info i).mp m
    obtain ⟨x,l,r⟩ := h.via n (fun t => (F'.plane i).ind.away (mem_sdiff.mp a).1 t (mem_sdiff.mp b).1)
    have k := forced81 h (F'.tight i g) a b n l r
    exact e ⟨x,mem_inter.mpr ⟨mem_inter.mpr ⟨l,r⟩,(mem_sdiff.mp k).1⟩⟩
  change R.card = S.card
  rw [all,not_nonempty_iff_eq_empty.mp e]
#print axioms common172

end Shortcuts.Horizon.Trade
