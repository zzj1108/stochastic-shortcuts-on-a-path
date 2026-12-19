import HundredMain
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
include h s t in
theorem pencil101 (p : y ∈ G.N x) :
    (L.filter fun B => y ∈ B.pts).card = 8 := by
  have e : ∑ z ∈ G.N x, mult97 L z = ∑ _z ∈ G.N x, (8 : ℕ) := by
    rw [s.mass h,t,sum_const,smul_eq_mul,h.deg]
  have a := (sum_eq_sum_iff_of_le (fun z m => s.cap h m)).mp e y p
  unfold mult97 at a
  rw [sum_boole,Nat.cast_id] at a
  exact a

include h s in
theorem meet101 (b : B ∈ L) (d : D ∈ L) (ne : B ≠ D) :
    (block97 x B ∩ block97 x D).card = 1 := by
  rw [meet97 h (s.tight B b) (s.tight D d) ne s.mem (s.out B b) (s.out D d)]
  exact single84 h ((sym B C).trans (s.tight B b)) (s.tight D d) ne

include h s t in
theorem plane101 (p : y ∈ G.N x) (q : z ∈ G.N x) (ne : y ≠ z) :
    ∃! B, B ∈ L ∧ y ∈ B.pts ∧ z ∈ B.pts := by
  let P := L.filter fun B => y ∈ B.pts
  let f := fun B : Large G => (block97 x B).erase y
  have dis : Set.PairwiseDisjoint (↑P : Set (Large G)) f := by
    intro B b D d n
    obtain ⟨b₁,b₂⟩ := mem_filter.mp b
    obtain ⟨d₁,d₂⟩ := mem_filter.mp d
    apply disjoint_left.mpr
    intro u a c
    exact (mem_erase.mp a).1 (card_le_one.mp (meet101 h s b₁ d₁ n).le u
      (mem_inter.mpr ⟨(mem_erase.mp a).2,(mem_erase.mp c).2⟩) y
      (mem_inter.mpr ⟨mem_inter.mpr ⟨p,b₂⟩,mem_inter.mpr ⟨p,d₂⟩⟩))
  have size (B : Large G) (b : B ∈ P) : (f B).card = 7 := by
    obtain ⟨a,c⟩ := mem_filter.mp b
    unfold f
    rw [card_erase_of_mem (show y ∈ block97 x B from mem_inter.mpr ⟨p,c⟩),
      show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B a)]
  have eq : P.biUnion f = (G.N x).erase y := by
    apply eq_of_subset_of_card_le
    · intro u m
      obtain ⟨B,_,a⟩ := mem_biUnion.mp m
      exact mem_erase.mpr ⟨(mem_erase.mp a).1,(mem_inter.mp (mem_erase.mp a).2).1⟩
    rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,
      show P.card = 8 from pencil101 h s t p,card_erase_of_mem p,h.deg]
  obtain ⟨B,b,a⟩ := mem_biUnion.mp (eq.symm ▸ (mem_erase.mpr ⟨ne.symm,q⟩ : z ∈ (G.N x).erase y) : z ∈ P.biUnion f)
  refine ⟨B,⟨(mem_filter.mp b).1,(mem_filter.mp b).2,(mem_inter.mp (mem_erase.mp a).2).2⟩,?_⟩
  rintro D ⟨d,r,v⟩
  apply Classical.byContradiction; intro n
  exact disjoint_left.mp (dis (show D ∈ P from mem_filter.mpr ⟨d,r⟩) b n)
    (mem_erase.mpr ⟨ne.symm,mem_inter.mpr ⟨q,v⟩⟩) a
#print axioms pencil101
#print axioms meet101
#print axioms plane101

end Shortcuts.Horizon.Trade
