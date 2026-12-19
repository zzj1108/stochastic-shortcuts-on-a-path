import SynthesisFinalMain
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
def out181 (C : Large G) := univ \ C.pts
def ext181 (C : Large G) (x : V) := G.N x \ C.pts
def two181 (C : Large G) (x : V) :=
  (ext181 C x).biUnion fun y => (ext181 C y).erase x

include h in
theorem size181 (o : x ∉ C.pts) : (ext181 C x).card = 49 := by
  have a := card_sdiff_add_card_inter (G.N x) C.pts
  rw [h.deg,h.coclique400 C.ind C.sz x o] at a
  unfold ext181
  omega
include h in
theorem second181 (o : x ∉ C.pts) : (two181 C x).card = 2352 := by
  have dis : Set.PairwiseDisjoint (↑(ext181 C x) : Set V)
      (fun y => (ext181 C y).erase x) := by
    intro y p z q n
    apply disjoint_left.mpr
    intro u a b
    exact n (h.only (mem_erase.mp a).1 (G.sym (mem_sdiff.mp (mem_erase.mp a).2).1)
      (mem_sdiff.mp p).1 (G.sym (mem_sdiff.mp (mem_erase.mp b).2).1) (mem_sdiff.mp q).1)
  have count (y : V) (p : y ∈ ext181 C x) : ((ext181 C y).erase x).card = 48 := by
    rw [card_erase_of_mem (show x ∈ ext181 C y from mem_sdiff.mpr ⟨G.sym (mem_sdiff.mp p).1,o⟩),
      size181 h (mem_sdiff.mp p).2]
  rw [two181,card_biUnion dis,sum_congr rfl count,sum_const,smul_eq_mul,size181 h o]

include h in
theorem rest181 (o : x ∉ C.pts) :
    (out181 C \ (insert x (ext181 C x) ∪ two181 C x)).card = 448 := by
  have sub : insert x (ext181 C x) ∪ two181 C x ⊆ out181 C := by
    intro y a
    refine mem_sdiff.mpr ⟨mem_univ _,?_⟩
    rcases mem_union.mp a with l|l
    · rcases mem_insert.mp l with rfl|m
      · exact o
      exact (mem_sdiff.mp m).2
    obtain ⟨z,_,j⟩ := mem_biUnion.mp l
    exact (mem_sdiff.mp (mem_erase.mp j).2).2
  have dis : Disjoint (insert x (ext181 C x)) (two181 C x) := by
    apply disjoint_left.mpr
    intro y a b
    obtain ⟨z,p,j⟩ := mem_biUnion.mp b
    rcases mem_insert.mp a with e|m
    · exact (mem_erase.mp j).1 e
    exact h.triangle (mem_sdiff.mp p).1 (mem_sdiff.mp m).1 (mem_sdiff.mp (mem_erase.mp j).2).1
  rw [card_sdiff sub,card_union_of_disjoint dis,second181 h o,
    card_insert_of_not_mem (show x ∉ ext181 C x from fun m => G.loop _ (mem_sdiff.mp m).1),
    size181 h o,out181,card_sdiff (subset_univ _),card_univ,h.order_from_row,C.sz]
  norm_num
#print axioms size181
#print axioms second181
#print axioms rest181

end Shortcuts.Horizon.Trade
