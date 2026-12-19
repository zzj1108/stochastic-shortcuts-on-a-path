import SectionsMain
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
def Flat162 (C : Large G) (P : Finset V) : Prop :=
  P ⊆ C.pts ∧ P.card = 57 ∧
  ∀ y ∉ C.pts, 2 ≤ (line161 C y ∩ P).card → line161 C y ⊆ P
def labels162 (C : Large G) (P : Finset V) :=
  univ.filter fun y => y ∉ C.pts ∧ line161 C y ⊆ P
variable {P : Finset V}
include h in
theorem flat162 (d : dist C B = 57) : Flat162 C (add B C) := by
  refine ⟨sdiff_subset,(sym B C).trans d,?_⟩
  intro y o a
  apply (contained161 h d o).mpr
  by_contra n
  rw [section161 h d o,if_neg n] at a
  omega

include h in
theorem count162 (p : Flat162 C P) : (labels162 C P).card = 57 ∧
    ∀ y ∉ C.pts, y ∉ labels162 C P → (line161 C y ∩ P).card = 1 := by
  let X := univ \ C.pts
  let r := fun y => (line161 C y ∩ P).card
  have eq (y : V) (_ : y ∈ X) : r y = (P.filter fun x => y ∈ G.N x).card := by
    unfold r
    congr 1
    ext x
    simp only [line161,mem_inter,mem_filter]
    have i : y ∈ G.N x ↔ x ∈ G.N y := ⟨fun m => G.sym m,fun m => G.sym m⟩
    have := @p.1 x
    tauto
  have mass : ∑ y ∈ X, r y = 57*57 := by
    rw [sum_congr rfl eq, degreeSum131 X P (fun y x => y ∈ G.N x)]
    have a (x : V) (m : x ∈ P) : (X.filter fun y => y ∈ G.N x).card = 57 := by
      have e : X.filter (fun y => y ∈ G.N x) = G.N x := by
        ext y
        simp only [X,mem_filter,mem_sdiff,mem_univ,true_and]
        exact and_iff_right_of_imp (C.ind.away (p.1 m))
      rw [e,h.deg]
    rw [sum_congr rfl a,sum_const,smul_eq_mul,p.2.1]
  have nz (x : V) (m : x ∈ P) :
      ((G.N x).filter fun y => y ∈ labels162 C P).card = 8 := by
    let S := (G.N x).filter fun y => y ∈ labels162 C P
    have part (y : V) (a : y ∈ S) : ((P.erase x).filter fun u => u ∈ G.N y).card = 7 := by
      obtain ⟨b,j⟩ := mem_filter.mp a
      obtain ⟨_,o,sub⟩ := mem_filter.mp j
      have e : (P.erase x).filter (fun u => u ∈ G.N y) = (line161 C y).erase x := by
        ext u
        simp only [mem_filter,mem_erase,line161,mem_inter]
        have i := @p.1 u
        have k : u ∈ G.N y ∧ u ∈ C.pts → u ∈ P := fun g => sub (mem_inter.mpr g)
        tauto
      rw [e,card_erase_of_mem (show x ∈ line161 C y from mem_inter.mpr ⟨G.sym b,p.1 m⟩),
        line161,h.coclique400 C.ind C.sz y o]
    have one (u : V) (a : u ∈ P.erase x) : (S.filter fun y => u ∈ G.N y).card = 1 := by
      obtain ⟨n,k⟩ := mem_erase.mp a
      obtain ⟨y,i,j⟩ := h.via n (fun e => C.ind.away (p.1 k) e (p.1 m))
      have o := C.ind.away (p.1 m) j
      have sub := p.2.2 y o (one_lt_card.mpr ⟨u,mem_inter.mpr ⟨mem_inter.mpr ⟨G.sym i,p.1 k⟩,k⟩,
        x,mem_inter.mpr ⟨mem_inter.mpr ⟨G.sym j,p.1 m⟩,m⟩,n⟩)
      apply card_eq_one.mpr
      refine ⟨y,eq_singleton_iff_unique_mem.mpr ⟨mem_filter.mpr ⟨mem_filter.mpr
        ⟨j,mem_filter.mpr ⟨mem_univ _,o,sub⟩⟩,G.sym i⟩,?_⟩⟩
      intro z l
      exact h.only n (G.sym (mem_filter.mp l).2) (mem_filter.mp (mem_filter.mp l).1).1 i j
    have u := degreeSum131 S (P.erase x) (fun y i => i ∈ G.N y)
    rw [sum_congr rfl part,sum_congr rfl one,sum_const,sum_const,smul_eq_mul,smul_eq_mul,
      card_erase_of_mem m,p.2.1] at u
    change S.card = 8
    omega
  have top (y : V) (a : y ∈ labels162 C P) : r y = 8 := by
    obtain ⟨_,o,k⟩ := mem_filter.mp a
    unfold r
    rw [inter_eq_left.mpr k,line161,h.coclique400 C.ind C.sz y o]
  have i := degreeSum131 (labels162 C P) P (fun y x => y ∈ G.N x)
  have j (y : V) (a : y ∈ labels162 C P) : (P.filter fun x => y ∈ G.N x).card = 8 :=
    (eq y (mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp a).2.1⟩)).symm.trans (top y a)
  have k (x : V) (m : x ∈ P) : ((labels162 C P).filter fun y => y ∈ G.N x).card = 8 := by
    rw [←nz x m]
    congr 1
    ext; simp only [mem_filter,and_comm]
  rw [sum_congr rfl j,sum_congr rfl k,sum_const,sum_const,smul_eq_mul,smul_eq_mul,p.2.1] at i
  have sz : (labels162 C P).card = 57 := by omega
  refine ⟨sz,?_⟩
  have sub : labels162 C P ⊆ X := fun y m => mem_sdiff.mpr ⟨mem_univ _,(mem_filter.mp m).2.1⟩
  have low (y : V) (a : y ∈ X \ labels162 C P) : r y ≤ 1 := by
    obtain ⟨m,n⟩ := mem_sdiff.mp a
    have o := (mem_sdiff.mp m).2
    by_contra! bad
    exact n (mem_filter.mpr ⟨mem_univ _,o,p.2.2 y o bad⟩)
  intro y o n
  apply (sum_eq_sum_iff_of_le low).mp _ y (mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,o⟩,n⟩)
  have u := sum_sdiff sub (f := r)
  rw [mass,sum_congr rfl top,sum_const,smul_eq_mul,sz] at u
  rw [sum_const,smul_eq_mul,card_sdiff sub,sz]
  have xc : X.card = 2850 := by
    unfold X
    rw [card_sdiff (subset_univ _),card_univ,h.order_from_row,C.sz]
    norm_num
  rw [xc]
  omega
#print axioms flat162
#print axioms count162

end Shortcuts.Horizon.Trade
