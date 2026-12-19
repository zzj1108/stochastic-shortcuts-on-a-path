import ProjectiveMain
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
def Local155 (C : Large G) := ∀ x ∈ C.pts, ∀ y ∈ G.N x, ∀ z ∈ G.N x, y ≠ z →
  ∃ P : Finset V, P ⊆ G.N x ∧ P.card = 8 ∧ y ∈ P ∧ z ∈ P ∧ (pool143 C x P).card = 49

include h s in
theorem pool155 (a : B ∈ L) : pool143 C x (block97 x B) = fib102 C x B := by
  have sz : (block97 x B).card = 8 := h.coclique400 B.ind B.sz x (s.out B a)
  ext z
  constructor
  · intro e
    obtain ⟨_,o,r,k⟩ := mem_filter.mp e
    obtain ⟨y,p,u,q,n⟩ := one_lt_card.mp (show 1 < (block97 x B).card by omega)
    exact mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨capture142 h s a (k.symm ▸ p) (k.symm ▸ q)
      n (mem_inter.mp p).2 (mem_inter.mp q).2,o⟩,r⟩
  intro e
  obtain ⟨bz,o,r⟩ := parts102 e
  refine mem_filter.mpr ⟨mem_univ _,o,r,eq_of_subset_of_card_le ?_ (by rw [sz,shadowSize142 h s o r])⟩
  intro y m
  obtain ⟨p,u,k,d⟩ := mem_filter.mp m
  exact mem_inter.mpr ⟨p,(del103 h s a p k).mp (B.ind.away bz d)⟩

variable (f : Exact153 C L)
include h f in
theorem criterion155 : L.card = 400 ↔ Local155 C := by
  constructor
  · intro sz x m y p z q n
    obtain ⟨B,⟨a,i,j⟩,_⟩ := plane154 h f sz m p q n
    have o := B.ind.away (mem_sdiff.mp i).1 (G.sym p)
    have b : B ∈ omit154 L x := mem_filter.mpr ⟨a,o⟩
    exact ⟨block97 x B,inter_subset_left,h.coclique400 B.ind B.sz x o,
      mem_inter.mpr ⟨p,(mem_sdiff.mp i).1⟩,mem_inter.mpr ⟨q,(mem_sdiff.mp j).1⟩,
      (congrArg card (pool155 h (family154 f m) b)).trans (size102 h (family154 f m) b)⟩
  intro loc
  have eq (y : V) (a : y ∈ univ \ C.pts) : load80 C L y = 8 := by
    have sz := h.coclique400 C.ind C.sz y (mem_sdiff.mp a).2
    obtain ⟨x,m⟩ := card_pos.mp (show 0 < (G.N y ∩ C.pts).card by omega)
    obtain ⟨l,u⟩ := mem_inter.mp m
    have p := G.sym l
    have s := family154 f u
    have e : absent141 x y (omit154 L x) = {y} := by
      apply Subset.antisymm _ (singleton_subset_iff.mpr (miss141 p))
      intro z k
      apply mem_singleton.mpr
      by_contra n
      obtain ⟨P,sub,w,i,j,c⟩ := loc x u y p z (mem_sdiff.mp k).1 (Ne.symm n)
      obtain ⟨B,d,o,r,_⟩ := build146 h s sub w c
      rw [←r] at i j
      exact apart141 k n (show B ∈ omit154 L x from mem_filter.mpr ⟨f.all B d,o⟩)
        (mem_inter.mp i).2 (mem_inter.mp j).2
    have v := vacancy141 h s p
    rw [e,card_singleton] at v
    have r : mult97 (omit154 L x) y = 8 := by omega
    rw [←r]
    unfold load80 mult97 omit154
    rw [sum_boole,sum_boole,filter_filter]
    congr 2
    ext B
    simp only [mem_filter,add,mem_sdiff]
    have g := fun l => B.ind.away (a := x) l p
    have d := C.ind.away u p
    tauto
  have r := (moments80 L h f.adj).1
  rw [sum_congr rfl eq,sum_const,smul_eq_mul,card_sdiff (subset_univ _),card_univ,h.order_from_row,C.sz] at r
  norm_num at r
  omega
#print axioms pool155
#print axioms criterion155

end Shortcuts.Horizon.Trade
