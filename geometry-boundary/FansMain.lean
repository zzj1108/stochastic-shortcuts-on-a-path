import TransversalsMain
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
def fan165 (C : Large G) (x y : V) :=
  insert x ((shadow142 C x y).biUnion (cls103 C x))
omit [Fintype V] [Nonempty V] in
theorem empty165 (m : x ∈ C.pts) : Family97 C x ∅ := by
  exact ⟨m,by simp,by simp⟩
include h in
theorem size165 (m : x ∈ C.pts) (o : y ∉ C.pts) (n : y ∉ G.N x) :
    fan165 C x y ⊆ C.pts ∧ (fan165 C x y).card = 57 ∧ line161 C y ⊆ fan165 C x y := by
  have s := empty165 m
  let P := shadow142 C x y
  have sub : P ⊆ G.N x := filter_subset _ _
  have sz : P.card = 8 := shadowSize142 h s o n
  let D := insert x (P.biUnion (cls103 C x))
  have dc : D ⊆ C.pts := by
    apply insert_subset s.mem
    intro i a
    obtain ⟨j,_,u⟩ := mem_biUnion.mp a
    exact (data103 u).2.2
  have ds : D.card = 57 := by
    have o : x ∉ P.biUnion (cls103 C x) := by
      intro m
      obtain ⟨_,_,i⟩ := mem_biUnion.mp m
      exact (data103 i).1 rfl
    have dis : Set.PairwiseDisjoint (↑P : Set V) (cls103 C x) := by
      intro i a j b n
      apply disjoint_left.mpr
      intro u m l
      obtain ⟨k,_,c⟩ := data103 m
      exact n ((class103 h s c k).unique ⟨sub a,m⟩ ⟨sub b,l⟩)
    unfold D
    rw [card_insert_of_not_mem o,card_biUnion dis,sum_congr rfl (fun _ a => size103 h s (sub a)),
      sum_const,smul_eq_mul,sz]
  refine ⟨dc,ds,?_⟩
  intro u a
  obtain ⟨r,k⟩ := mem_inter.mp a
  obtain ⟨p,i,j⟩ := (class103 h s k (fun e => n (e ▸ G.sym r))).exists
  exact mem_insert_of_mem (mem_biUnion.mpr ⟨p,mem_filter.mpr ⟨i,u,j,r⟩,j⟩)

include h in
theorem span165 {P : Finset V} (f : Flat162 C P) (m : x ∈ P)
    (o : y ∉ C.pts) (n : y ∉ G.N x) (l : line161 C y ⊆ P) : fan165 C x y = P := by
  apply eq_of_subset_of_card_le _ (by rw [f.2.1,(size165 h (f.1 m) o n).2.1])
  apply insert_subset m
  intro u a
  obtain ⟨p,k,j⟩ := mem_biUnion.mp a
  obtain ⟨r,v,b,d⟩ := mem_filter.mp k
  obtain ⟨ne,g,c⟩ := data103 b
  have t := l (mem_inter.mpr ⟨d,c⟩)
  exact f.2.2 p (C.ind.away (f.1 m) r) (one_lt_card.mpr
    ⟨v,mem_inter.mpr ⟨mem_inter.mpr ⟨g,c⟩,t⟩,x,mem_inter.mpr
      ⟨mem_inter.mpr ⟨G.sym r,f.1 m⟩,m⟩,ne⟩) (mem_erase.mp j).2
#print axioms size165
#print axioms span165

end Shortcuts.Horizon.Trade
