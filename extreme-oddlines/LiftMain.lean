import PairingMain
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
theorem build146 (sub : P ⊆ G.N x) (sz : P.card = 8)
    (cnt : (pool143 C x P).card = 49) :
    ∃ B : Large G, dist C B = 57 ∧ x ∉ B.pts ∧ block97 x B = P ∧ fib102 C x B = pool143 C x P := by
  let Q := pool143 C x P
  let D := insert x (P.biUnion (cls103 C x))
  let A := P ∪ Q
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
  have info (z : V) (m : z ∈ Q) : z ∉ C.pts ∧ z ∉ G.N x ∧ shadow142 C x z = P :=
    (mem_filter.mp m).2
  have ac : Disjoint A C.pts := by
    apply disjoint_left.mpr
    intro z m
    rcases mem_union.mp m with p|q
    · exact C.ind.away s.mem (sub p)
    exact (info z q).1
  have aq : Disjoint P Q := disjoint_left.mpr fun z p q => (info z q).2.1 (sub p)
  have asz : A.card = 57 := by
    unfold A
    rw [card_union_of_disjoint aq,sz,show Q.card = 49 from cnt]
  have sep (z : V) (a : z ∈ A) (u : V) (m : u ∈ C.pts) (k : u ∈ G.N z) : u ∈ D := by
    by_cases e : u = x
    · exact mem_insert.mpr (.inl e)
    apply mem_insert_of_mem
    rcases mem_union.mp a with p|q
    · exact mem_biUnion.mpr ⟨z,p,mem_erase.mpr ⟨e,mem_inter.mpr ⟨k,m⟩⟩⟩
    obtain ⟨j,⟨jp,jc⟩,_⟩ := class103 h s m e
    have t : j ∈ shadow142 C x z := mem_filter.mpr ⟨jp,u,jc,k⟩
    rw [(info z q).2.2] at t
    exact mem_biUnion.mpr ⟨j,t,jc⟩
  have pq (i : V) (a : i ∈ P) (z : V) (m : z ∈ Q) (e : z ∈ G.N i) : False := by
    obtain ⟨u,⟨k,l⟩,_⟩ := at143 h m a
    exact h.triangle e (data103 k).2.1 l
  have ind : Independent G ((C.pts \ D) ∪ A) := by
    intro z a
    apply card_eq_zero.mpr
    apply not_nonempty_iff_eq_empty.mp
    rintro ⟨u,r⟩
    obtain ⟨l,m⟩ := mem_inter.mp r
    rcases mem_union.mp a with j|j <;> rcases mem_union.mp m with k|k
    · exact C.ind.away (mem_sdiff.mp j).1 l (mem_sdiff.mp k).1
    · exact (mem_sdiff.mp j).2 (sep u k z (mem_sdiff.mp j).1 (G.sym l))
    · exact (mem_sdiff.mp k).2 (sep z j u (mem_sdiff.mp k).1 l)
    rcases mem_union.mp j with a|a <;> rcases mem_union.mp k with b|b
    · exact h.triangle (sub a) (sub b) l
    · exact pq _ a _ b l
    · exact pq _ b _ a (G.sym l)
    exact (independent145 h s sub sz cnt).away a l b
  have card : ((C.pts \ D) ∪ A).card = 400 := by
    rw [card_union_of_disjoint (Disjoint.mono_left sdiff_subset ac.symm),card_sdiff dc,C.sz,ds,asz]
  let B : Large G := ⟨_,ind,card⟩
  have ad : add C B = A := by
    ext z
    change z ∈ ((C.pts \ D) ∪ A) \ C.pts ↔ z ∈ A
    simp only [mem_sdiff,mem_union]
    have no : z ∈ A → z ∉ C.pts := fun j => disjoint_left.mp ac j
    tauto
  refine ⟨B,show (add C B).card = 57 by rw [ad,asz],?_,?_,?_⟩
  · intro m
    rcases mem_union.mp m with a|a
    · exact (mem_sdiff.mp a).2 (mem_insert_self _ _)
    exact disjoint_left.mp ac a s.mem
  · ext z
    constructor
    · intro a
      obtain ⟨l,m⟩ := mem_inter.mp a
      rcases mem_union.mp m with b|b
      · exact (C.ind.away s.mem l (mem_sdiff.mp b).1).elim
      exact (mem_union.mp b).resolve_right (fun q => (info z q).2.1 l)
    exact fun a => mem_inter.mpr ⟨sub a,mem_union_right _ (mem_union_left _ a)⟩
  rw [fib102,ad]
  ext z
  exact ⟨fun a => (mem_union.mp (mem_sdiff.mp a).1).resolve_left
    (fun p => (mem_sdiff.mp a).2 (sub p)),fun q => mem_sdiff.mpr ⟨mem_union_right _ q,(info z q).2.1⟩⟩

include h s in
theorem lift146 (p : y ∈ G.N x) (r : mult97 L y = 7) :
    ∃ B : Large G, B ∉ L ∧ dist C B = 57 ∧ x ∉ B.pts ∧ block97 x B = absent141 x y L := by
  have sz : (absent141 x y L).card = 8 := by have := vacancy141 h s p;omega
  obtain ⟨B,d,o,e,_⟩ := build146 (P := absent141 x y L) h s sdiff_subset sz (poolSize143 h s p r)
  refine ⟨B,?_,d,o,e⟩
  intro m
  have a := trace141 h s p r m
  rw [e] at a
  simp [sz] at a

#print axioms build146
#print axioms lift146

end Shortcuts.Horizon.Trade
