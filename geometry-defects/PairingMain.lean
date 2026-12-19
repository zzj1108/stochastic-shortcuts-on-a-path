import ArrayRowsMain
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
include h s in
theorem common145 (sub : P ⊆ G.N x) (sz : P.card = 8)
    (cnt : (pool143 C x P).card = 49) (m : z ∈ pool143 C x P) (n : w ∈ pool143 C x P)
    (ne : w ≠ z) : ∃! u, u ∈ C.pts ∧ u ∈ G.N z ∧ u ∈ G.N w := by
  let Q := pool143 C x P
  let I := G.N z ∩ C.pts
  let f := fun u => (Q.filter fun a => u ∈ G.N a).erase z
  obtain ⟨_,zc,o,eq⟩ := mem_filter.mp m
  have size (i : V) (l : i ∈ I) : (f i).card = 6 := by
    obtain ⟨iz,ic⟩ := mem_inter.mp l
    obtain ⟨j,⟨a,b⟩,_⟩ := class103 h s ic (fun e => o (e ▸ G.sym iz))
    have jp : j ∈ P := eq ▸ (show j ∈ shadow142 C x z from mem_filter.mpr ⟨a,i,b,iz⟩)
    unfold f Q
    rw [card_erase_of_mem (mem_filter.mpr ⟨m,iz⟩),frequency144 h s sub sz cnt jp b]
  have dis : Set.PairwiseDisjoint (↑I : Set V) f := by
    intro i ii j jj diff
    apply disjoint_left.mpr
    intro a b c
    exact diff (h.only (mem_erase.mp b).1 (mem_filter.mp (mem_erase.mp b).2).2
      (show i ∈ G.N z from (mem_inter.mp ii).1)
      (mem_filter.mp (mem_erase.mp c).2).2 (mem_inter.mp jj).1)
  have cover : I.biUnion f = Q.erase z := by
    apply eq_of_subset_of_card_le
    · intro a l
      obtain ⟨i,_,u⟩ := mem_biUnion.mp l
      exact mem_erase.mpr ⟨(mem_erase.mp u).1,(mem_filter.mp (mem_erase.mp u).2).1⟩
    rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,
      show I.card = 8 from h.coclique400 C.ind C.sz z zc,card_erase_of_mem m,show Q.card = 49 from cnt]
  have wm : w ∈ I.biUnion f := by rw [cover]; exact mem_erase.mpr ⟨ne,n⟩
  obtain ⟨i,l,u⟩ := mem_biUnion.mp wm
  have a := (mem_inter.mp l).1
  have b := (mem_filter.mp (mem_erase.mp u).2).2
  exact ⟨i,⟨(mem_inter.mp l).2,a,b⟩,fun _ q => h.only ne.symm q.2.1 q.2.2 a b⟩

include h s in
theorem independent145 (sub : P ⊆ G.N x) (sz : P.card = 8)
    (cnt : (pool143 C x P).card = 49) : Independent G (pool143 C x P) := by
  intro z m
  apply card_eq_zero.mpr
  apply not_nonempty_iff_eq_empty.mp
  rintro ⟨w,n⟩
  obtain ⟨a,b⟩ := mem_inter.mp n
  obtain ⟨u,⟨_,l,r⟩,_⟩ := common145 h s sub sz cnt m b (fun e => G.loop z (e ▸ a))
  exact h.triangle a l r
#print axioms common145
#print axioms independent145

end Shortcuts.Horizon.Trade
