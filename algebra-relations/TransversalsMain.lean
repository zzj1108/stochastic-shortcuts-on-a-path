import QuadrangleMain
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
variable {P : Finset V}
include h in
theorem build164 (p : Flat162 C P) :
    ∃! B : Large G, dist C B = 57 ∧ add B C = P := by
  let R := labels162 C P
  have off : ∀ y ∈ R, y ∉ C.pts := fun _ a => (mem_filter.mp a).2.1
  have pack : packing G C.pts R := by
    refine ⟨off,?_⟩
    intro y a z b n
    obtain ⟨x,m,i,j⟩ := meet163 h p a b
    ext u; simp only [not_mem_empty,iff_false]
    intro t
    obtain ⟨l,k⟩ := mem_inter.mp t
    obtain ⟨o,e⟩ := (mem_family (off y a)).mp l
    have r := ((mem_family (off z b)).mp k).2
    rcases e with rfl|g <;> rcases r with rfl|w
    · exact n rfl
    · exact h.triangle j i w
    · exact h.triangle i j g
    exact o ((h.only n g w (G.sym i) (G.sym j)).symm ▸ m)
  have eq : footprint G C.pts R = P := by
    apply Subset.antisymm
    · intro x e
      obtain ⟨y,a,m⟩ := mem_biUnion.mp e
      exact (mem_filter.mp a).2.2 m
    intro x m
    obtain ⟨y,a⟩ := card_pos.mp (show 0 < ((G.N x).filter fun y => y ∈ R).card by
      rw [show ((G.N x).filter fun y => y ∈ R).card = 8 from pencil163 h p x m];decide)
    exact mem_biUnion.mpr ⟨y,(mem_filter.mp a).2,mem_inter.mpr ⟨G.sym (mem_filter.mp a).1,p.1 m⟩⟩
  have ind := swap h C.ind pack
  rw [eq] at ind
  have dis : Disjoint (C.pts \ P) R :=
    disjoint_left.mpr fun x a b => off x b (mem_sdiff.mp a).1
  have sz : R.card = 57 := (count162 h p).1
  let B : Large G := ⟨_,ind,by rw [card_union_of_disjoint dis,card_sdiff p.1,C.sz,p.2.1,sz]⟩
  have e : add B C = P := by
    ext x
    change x ∈ C.pts \ ((C.pts \ P) ∪ R) ↔ _
    simp only [mem_sdiff,mem_union]
    have u := @p.1 x
    have a := off x
    tauto
  have d : dist C B = 57 := (sym C B).trans (show (add B C).card = 57 by rw [e,p.2.1])
  refine ⟨B,⟨d,e⟩,?_⟩
  rintro D ⟨k,t⟩
  apply same
  ext x
  by_cases m : x ∈ C.pts
  · have u : x ∈ add D C ↔ x ∈ add B C := by rw [t,e]
    simp only [add,mem_sdiff] at u
    tauto
  have u := contained161 h k m
  have v := contained161 h d m
  rw [t] at u
  rw [e] at v
  simp only [add,mem_sdiff] at u v
  tauto
#print axioms build164

end Shortcuts.Horizon.Trade
