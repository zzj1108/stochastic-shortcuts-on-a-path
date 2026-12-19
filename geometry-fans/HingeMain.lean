import CellsMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
def trace83 (S : Large G) (x : V) := G.N x ∩ S.pts

theorem change83 (h : Moore G 57) (e : dist S T = 57) (a : x ∉ S.pts) (b : x ∉ T.pts) :
    (trace83 S x \ trace83 T x).card = 1 := by
  have f := perfect h ((sym T S).trans e) b
  rw [if_neg a,add_zero] at f
  have l : trace83 S x \ trace83 T x = G.N x ∩ add T S := by
    ext; simp only [trace83,mem_inter,add,mem_sdiff]; tauto
  rw [l]; exact f

omit [Fintype V] [Nonempty V] in
theorem drift83 (P Q L : Finset V) :
    (P ∩ Q).card ≤ (P ∩ L).card + (Q \ L).card := by
  have a : P ∩ Q ⊆ (P ∩ L) ∪ (Q \ L) := by
    intro y p
    simp only [mem_inter,mem_union,mem_sdiff] at *
    tauto
  exact (card_le_card a).trans (card_union_le _ _)

theorem loss83 (h : Moore G 57) (P : Finset V) (e : dist S T = 57)
    (a : x ∉ S.pts) (b : x ∉ T.pts) :
    (P ∩ trace83 S x).card ≤ (P ∩ trace83 T x).card + 1 := by
  simpa only [change83 h e a b] using drift83 P (trace83 S x) (trace83 T x)

omit [Fintype V] [Nonempty V] in
theorem collision83 (h : Moore G 57) (P : Finset V) (ne : x ≠ y) :
    (G.N x ∩ P).card + (G.N y ∩ P).card ≤ P.card+1 := by
  have l : (G.N x ∩ P) ∪ (G.N y ∩ P) ⊆ P :=
    union_subset inter_subset_right inter_subset_right
  have r : ((G.N x ∩ P) ∩ (G.N y ∩ P)).card ≤ 1 := by
    rw [card_le_one]
    intro a p b q
    simp only [mem_inter] at p q
    exact h.only ne p.1.1 p.2.1 q.1.1 q.2.1
  have u := card_le_card l
  have v := card_union_add_card_inter (G.N x ∩ P) (G.N y ∩ P)
  omega

omit [Fintype V] [Nonempty V] in
theorem overlap83 (a : x ∈ A.pts) (d : x ∈ D.pts) (B C : Large G) :
    trace83 B x ∩ trace83 C x = G.N x ∩ (add A B ∩ add D C) := by
  ext z
  simp only [trace83,add,mem_inter,mem_sdiff]
  exact ⟨fun p => ⟨p.1.1,⟨p.1.2,A.ind.away a p.1.1⟩,p.2.2,D.ind.away d p.1.1⟩,
    fun p => ⟨⟨p.1,p.2.1.1⟩,p.1,p.2.2.1⟩⟩
#print axioms change83
#print axioms loss83
#print axioms collision83
#print axioms overlap83
end Shortcuts.Horizon.Trade
