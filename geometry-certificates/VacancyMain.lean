import ValencyMain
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
def absent141 (x y : V) (L : Finset (Large G)) :=
  G.N x \ (L.filter (fun B => y ∈ B.pts)).biUnion (fun B => (block97 x B).erase y)
omit [Fintype V] [Nonempty V] in
theorem miss141 (p : y ∈ G.N x) : y ∈ absent141 x y L := by
  refine mem_sdiff.mpr ⟨p,?_⟩
  intro m
  obtain ⟨_,_,u⟩ := mem_biUnion.mp m
  exact (mem_erase.mp u).1 rfl
omit [Fintype V] [Nonempty V] in
theorem apart141 (a : z ∈ absent141 x y L) (n : z ≠ y) (b : B ∈ L)
    (r : y ∈ B.pts) : z ∉ B.pts :=
  fun m => (mem_sdiff.mp a).2 (mem_biUnion.mpr ⟨B,mem_filter.mpr ⟨b,r⟩,
    mem_erase.mpr ⟨n,mem_inter.mpr ⟨(mem_sdiff.mp a).1,m⟩⟩⟩)
include h s in
theorem vacancy141 (p : y ∈ G.N x) :
    (absent141 x y L).card + 7*mult97 L y = 57 := by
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
  have sub : P.biUnion f ⊆ G.N x := by
    intro u m
    obtain ⟨B,_,a⟩ := mem_biUnion.mp m
    exact (mem_inter.mp (mem_erase.mp a).2).1
  have c := card_sdiff_add_card_eq_card sub
  rw [card_biUnion dis,sum_congr rfl size,sum_const,smul_eq_mul,h.deg] at c
  unfold mult97
  rw [sum_boole,Nat.cast_id,mul_comm 7]
  exact c

include h s in
theorem trace141 (p : y ∈ G.N x) (r : mult97 L y = 7) (b : B ∈ L) :
    (block97 x B ∩ absent141 x y L).card = 1 := by
  by_cases m : y ∈ B.pts
  · have eq : block97 x B ∩ absent141 x y L = {y} := by
      apply eq_singleton_iff_unique_mem.mpr
      refine ⟨mem_inter.mpr ⟨mem_inter.mpr ⟨p,m⟩,miss141 p⟩,?_⟩
      intro z a
      exact Classical.byContradiction fun n => apart141 (mem_inter.mp a).2 n b m (mem_inter.mp (mem_inter.mp a).1).2
    rw [eq,card_singleton]
  let P := L.filter fun E => y ∈ E.pts
  have ne (E : Large G) (e : E ∈ P) : B ≠ E := fun i => m (i.symm ▸ (mem_filter.mp e).2)
  have get (E : Large G) (e : E ∈ P) := meet125 h s b (mem_filter.mp e).1 (ne E e)
  choose! f u v using get
  have inj : Set.InjOn f ↑P := by
    intro E e F a eq
    obtain ⟨l,k⟩ := mem_filter.mp e
    obtain ⟨j,w⟩ := mem_filter.mp a
    by_contra n
    exact m ((same109 h s l j n (v E e) (eq.symm ▸ v F a)
      (mem_inter.mpr ⟨p,k⟩) (mem_inter.mpr ⟨p,w⟩)) ▸ (mem_inter.mp (u E e)).2)
  have eq : block97 x B ∩ absent141 x y L = block97 x B \ P.image f := by
    ext z
    constructor
    · intro a
      obtain ⟨l,o⟩ := mem_inter.mp a
      refine mem_sdiff.mpr ⟨l,?_⟩
      intro j
      obtain ⟨E,e,rfl⟩ := mem_image.mp j
      exact apart141 o (fun i => m (i ▸ (mem_inter.mp l).2)) (mem_filter.mp e).1
        (mem_filter.mp e).2 (mem_inter.mp (v E e)).2
    intro a
    obtain ⟨l,o⟩ := mem_sdiff.mp a
    refine mem_inter.mpr ⟨l,mem_sdiff.mpr ⟨(mem_inter.mp l).1,?_⟩⟩
    intro j
    obtain ⟨E,e,w⟩ := mem_biUnion.mp j
    exact o (mem_image.mpr ⟨E,e,same109 h s b (mem_filter.mp e).1 (ne E e)
      (u E e) (v E e) l (mem_erase.mp w).2⟩)
  unfold mult97 at r
  rw [sum_boole,Nat.cast_id] at r
  rw [eq,card_sdiff (image_subset_iff.mpr u),card_image_of_injOn inj,
    show P.card = 7 from r,show (block97 x B).card = 8 from h.coclique400 B.ind B.sz x (s.out B b)]
#print axioms vacancy141
#print axioms trace141

end Shortcuts.Horizon.Trade
