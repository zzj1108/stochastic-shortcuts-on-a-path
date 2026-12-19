import ReconstructionMain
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
noncomputable def good167 (C : Large G) (x : V) :=
  ((univ \ C.pts) \ G.N x).filter fun y => Flat162 C (fan165 C x y)
variable (f : Exact153 C L)
include h f in
theorem goodCount167 (m : x ∈ C.pts) :
    (good167 C x).card = (omit154 L x).card * 49 := by
  have s := family154 f m
  have eq : good167 C x = (omit154 L x).biUnion (fib102 C x) := by
    ext y
    constructor
    · intro a
      obtain ⟨k,p⟩ := mem_filter.mp a
      obtain ⟨u,n⟩ := mem_sdiff.mp k
      have o := (mem_sdiff.mp u).2
      obtain ⟨B,d,i,j⟩ := (through166 h m o n).mp p
      exact mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨f.all B d,i⟩,mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨j,o⟩,n⟩⟩
    intro a
    obtain ⟨B,b,k⟩ := mem_biUnion.mp a
    obtain ⟨j,o,n⟩ := parts102 k
    exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,o⟩,n⟩,
      (through166 h m o n).mpr ⟨B,s.tight B b,s.out B b,j⟩⟩
  have dis : Set.PairwiseDisjoint (↑(omit154 L x) : Set (Large G)) (fib102 C x) := by
    intro B b D d n
    exact disjoint_left.mpr fun _ i j => n (sep102 h s b d i (parts102 j).1)
  rw [eq,card_biUnion dis,sum_congr rfl (fun _ a => size102 h s a),sum_const,smul_eq_mul]

include h in
theorem base167 (m : x ∈ C.pts) : ((univ \ C.pts) \ G.N x).card = 2793 := by
  have sub : G.N x ⊆ univ \ C.pts :=
    fun _ a => mem_sdiff.mpr ⟨mem_univ _,C.ind.away m a⟩
  rw [card_sdiff sub,card_sdiff (subset_univ _),card_univ,h.order_from_row,C.sz,h.deg]
  norm_num

include h f in
theorem point167 (m : x ∈ C.pts) :
    (omit154 L x).card = 57 ↔ ∀ y ∉ C.pts, y ∉ G.N x → Flat162 C (fan165 C x y) := by
  have a := goodCount167 h f m
  have u := base167 h m
  constructor
  · intro sz y o n
    have eq : good167 C x = (univ \ C.pts) \ G.N x :=
      eq_of_subset_of_card_le (filter_subset _ _) (by omega)
    have i : y ∈ good167 C x := eq.symm ▸ (show y ∈ (univ \ C.pts) \ G.N x from
      mem_sdiff.mpr ⟨mem_sdiff.mpr ⟨mem_univ _,o⟩,n⟩)
    exact (mem_filter.mp i).2
  intro all
  have eq : good167 C x = (univ \ C.pts) \ G.N x :=
    filter_true_of_mem (fun y i => all y (mem_sdiff.mp (mem_sdiff.mp i).1).2 (mem_sdiff.mp i).2)
  rw [eq,u] at a
  omega
#print axioms goodCount167
#print axioms point167

end Shortcuts.Horizon.Trade
