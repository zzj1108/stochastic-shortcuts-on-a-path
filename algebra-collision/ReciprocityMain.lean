import DualTradesMain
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
structure Completion175 (C : Large G) where
  graph : Net V
  moore : Moore graph 57
  ind : Independent graph C.pts
  keep : ∀ x ∉ C.pts, ∀ y ∉ C.pts, y ∈ graph.N x ↔ y ∈ G.N x

variable (J' : Completion175 C)
omit [Fintype V] [Nonempty V] in
theorem rowPack175 (m : x ∈ C.pts) : packing G C.pts (J'.graph.N x) := by
  have off := fun y (a : y ∈ J'.graph.N x) => J'.ind.away m a
  refine ⟨off,?_⟩
  intro y a z b n
  ext u
  simp only [not_mem_empty,iff_false]
  intro t
  obtain ⟨l,k⟩ := mem_inter.mp t
  obtain ⟨o,e⟩ := (mem_family (off y a)).mp l
  have r := ((mem_family (off z b)).mp k).2
  rcases e with rfl|g <;> rcases r with rfl|w
  · exact n rfl
  · exact J'.moore.triangle b a ((J'.keep z (off z b) _ o).mpr w)
  · exact J'.moore.triangle a b ((J'.keep y (off y a) _ o).mpr g)
  exact o ((J'.moore.only n ((J'.keep y (off y a) _ o).mpr g)
    ((J'.keep z (off z b) _ o).mpr w) (J'.graph.sym a) (J'.graph.sym b)).symm ▸ m)

include h in
theorem classify175 (m : x ∈ C.pts) :
    (∃ y ∈ C.pts, J'.graph.N x = G.N y) ∨
    (∃ B : Large G, dist C B = 57 ∧ J'.graph.N x = add C B) := by
  have p := rowPack175 J' m
  by_cases a : common G C.pts (J'.graph.N x)
  · obtain ⟨y,b,c⟩ := a
    exact .inl ⟨y,b,eq_of_subset_of_card_le c (by rw [h.deg,J'.moore.deg])⟩
  obtain ⟨T,i,u,e,_⟩ := (exchange_iff h C.ind C.sz p.1 (J'.moore.deg x)).mp ⟨p,a⟩
  refine .inr ⟨⟨T,i,u⟩,?_,e.symm⟩
  change (T \ C.pts).card = 57
  rw [e,J'.moore.deg]
#print axioms rowPack175
#print axioms classify175

end Shortcuts.Horizon.Trade
