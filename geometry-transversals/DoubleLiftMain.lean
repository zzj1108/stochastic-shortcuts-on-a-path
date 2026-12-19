import LiftMain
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
include h s in
theorem prescribed147 (P : Finset V) (sub : P ⊆ G.N x) (sz : P.card = 8)
    (hit : ∀ B ∈ L, (block97 x B ∩ P).card = 1)
    (a : y ∈ P) (r : mult97 L y = 7) :
    ∃ B : Large G, B ∉ L ∧ dist C B = 57 ∧ x ∉ B.pts ∧ block97 x B = P := by
  have eq : P = absent141 x y L := by
    apply eq_of_subset_of_card_le
    · intro z m
      refine mem_sdiff.mpr ⟨sub m,?_⟩
      intro k
      obtain ⟨B,b,d⟩ := mem_biUnion.mp k
      obtain ⟨l,u⟩ := mem_filter.mp b
      exact (mem_erase.mp d).1 (card_le_one.mp (hit B l).le z (mem_inter.mpr ⟨(mem_erase.mp d).2,m⟩)
        y (mem_inter.mpr ⟨mem_inter.mpr ⟨sub a,u⟩,a⟩))
    have := vacancy141 h s (sub a)
    omega
  rw [eq]
  exact lift146 h s (sub a) r

include h s in
theorem double147 (sz : L.card = 55) :
    ∃ U T : Finset V, U.card = 7 ∧ T.card = 7 ∧ Disjoint U T ∧ U ∪ T = level140 x L 7 ∧
      ∃ B D : Large G, B ∉ L ∧ D ∉ L ∧ B ≠ D ∧
        block97 x B = U ∪ level140 x L 6 ∧ block97 x D = T ∪ level140 x L 6 ∧
        Family97 C x (insert B (insert D L)) ∧ (insert B (insert D L)).card = 57 := by
  obtain ⟨U,T,u,t,d,e,j⟩ := traces140 h s sz
  have c := (profile140 h s sz).1
  have step (I : Finset V) (n : I.card = 7) (l : I ⊆ level140 x L 7)
      (m : ∀ B ∈ L, (block97 x B ∩ (I ∪ level140 x L 6)).card = 1) :
      ∃ B : Large G, B ∉ L ∧ dist C B = 57 ∧ x ∉ B.pts ∧ block97 x B = I ∪ level140 x L 6 := by
    have dis : Disjoint I (level140 x L 6) := by
      apply disjoint_left.mpr
      intro z a b
      have := (mem_filter.mp (l a)).2
      have := (mem_filter.mp b).2
      omega
    obtain ⟨y,a⟩ := card_pos.mp (show 0 < I.card by omega)
    exact prescribed147 h s _ (union_subset (l.trans (filter_subset _ _)) (filter_subset _ _))
      (by rw [card_union_of_disjoint dis,n,c]) m (mem_union_left _ a) (mem_filter.mp (l a)).2
  have su : U ⊆ level140 x L 7 := e ▸ subset_union_left
  have st : T ⊆ level140 x L 7 := e ▸ subset_union_right
  obtain ⟨B,b,bc,bx,bp⟩ := step U u su (fun _ l => (j _ l).1)
  obtain ⟨D,k,dc,dx,dp⟩ := step T t st (fun _ l => (j _ l).2)
  have ne : B ≠ D := by
    intro r
    obtain ⟨y,a⟩ := card_pos.mp (show 0 < U.card by omega)
    have m : y ∈ block97 x B := by rw [bp]; exact mem_union_left _ a
    rw [r,dp] at m
    have l := (mem_union.mp m).resolve_left (disjoint_left.mp d a)
    have := (mem_filter.mp (su a)).2
    have := (mem_filter.mp l).2
    omega
  refine ⟨U,T,u,t,d,e,B,D,b,k,ne,bp,dp,⟨s.mem,?_,?_⟩,?_⟩
  · intro F a
    simp only [mem_insert] at a
    rcases a with rfl|rfl|l
    · exact bc
    · exact dc
    exact s.tight F l
  · intro F a
    simp only [mem_insert] at a
    rcases a with rfl|rfl|l
    · exact bx
    · exact dx
    exact s.out F l
  rw [card_insert_of_not_mem (show B ∉ insert D L by simp [ne,b]),card_insert_of_not_mem k,sz]
#print axioms prescribed147
#print axioms double147

theorem no441_147 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) : M.card ≠ 441 := by
  intro sz
  obtain ⟨C,c,x,l,f,_⟩ := component140 h M closed conn sz
  obtain ⟨_,_,_,_,_,_,B,_,o,_,_,_,_,fam,_⟩ := double147 h f l
  have d := fam.tight B (mem_insert_self _ _)
  exact o (mem_filter.mpr ⟨closed C c B d,d⟩)
#print axioms no441_147

end Shortcuts.Horizon.Trade
