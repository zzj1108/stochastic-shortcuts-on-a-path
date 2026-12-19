import IncidencesMain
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
noncomputable def poor132 (C : Large G) (x : V) (L : Finset (Large G)) :=
  (G.N x).filter fun p => (bad128 C x L p).card ≥ 7
noncomputable def reg132 (C : Large G) (x : V) (L : Finset (Large G)) :=
  (full119 C x L).filter fun B => ((poor132 C x L).filter fun p => p ∈ B.pts).card ≤ 1
local notation "W" => reg132 C x L
include h s t in
theorem linear132 (P : Finset V) (D : Finset (Large G)) (a : P ⊆ G.N x) (d : D ⊆ L) :
    (∀ i ∈ P, ∀ j ∈ P, i ≠ j → (D.filter fun l => i ∈ l.pts ∧ j ∈ l.pts).card ≤ 1) ∧
    (∀ l ∈ D, ∀ k ∈ D, l ≠ k → (P.filter fun i => i ∈ l.pts ∧ i ∈ k.pts).card ≤ 1) := by
  constructor
  · intro i m j n ne
    apply card_le_one.mpr
    intro B b E e
    exact (plane101 h s t (a m) (a n) ne).unique
      ⟨d (mem_filter.mp b).1,(mem_filter.mp b).2⟩ ⟨d (mem_filter.mp e).1,(mem_filter.mp e).2⟩
  intro B b E e ne
  apply card_le_one.mpr
  intro i m j n
  obtain ⟨u,v,w⟩ := mem_filter.mp m
  obtain ⟨k,l,r⟩ := mem_filter.mp n
  exact same109 h s (d b) (d e) ne (mem_inter.mpr ⟨a u,v⟩) (mem_inter.mpr ⟨a u,w⟩)
    (mem_inter.mpr ⟨a k,l⟩) (mem_inter.mpr ⟨a k,r⟩)

include h s t in
theorem regular132 (sz : 33 ≤ (full119 C x L).card) :
    (full119 C x L).card ≤ (W).card + 2 := by
  let P := poor132 C x L
  let F := full119 C x L
  have pf : P ⊆ G.N x := filter_subset _ _
  have fl : F ⊆ L := filter_subset _ _
  obtain ⟨a,d⟩ := linear132 h s t P (L \ F) pf sdiff_subset
  have small : P.card ≤ 4 := (bounds131 P (L \ F) (fun i l => i ∈ l.pts) a d).1
    (by rw [card_sdiff fl,t];change 33 ≤ F.card at sz;omega) (fun _ m => (mem_filter.mp m).2)
  let D := F \ W
  have df : D ⊆ F := sdiff_subset
  have two (B : Large G) (m : B ∈ D) :
      2 ≤ (P.filter fun p => p ∈ B.pts).card := by
    obtain ⟨l,o⟩ := mem_sdiff.mp m
    exact Nat.lt_of_not_ge (fun i => o (mem_filter.mpr ⟨l,i⟩))
  -- Distinct exceptional full lines cannot share a poor point.
  have one (p : V) (m : p ∈ P) : (D.filter fun B => p ∈ B.pts).card ≤ 1 := by
    have l := pencil101 h s t (pf m)
    have b : 7 ≤ (bad128 C x L p).card := (mem_filter.mp m).2
    have sub : (D.filter fun B => p ∈ B.pts) ∪ bad128 C x L p ⊆ L.filter fun B => p ∈ B.pts := by
      intro B k
      rcases mem_union.mp k with u|u
      · exact mem_filter.mpr ⟨fl (df (mem_filter.mp u).1),(mem_filter.mp u).2⟩
      exact mem_filter.mpr ⟨(mem_sdiff.mp (mem_filter.mp u).1).1,(mem_filter.mp u).2⟩
    have z := card_le_card sub
    have dis : Disjoint (D.filter fun B => p ∈ B.pts) (bad128 C x L p) := disjoint_left.mpr (fun _ i j =>
      (mem_sdiff.mp (mem_filter.mp j).1).2 (df (mem_filter.mp i).1))
    rw [card_union_of_disjoint dis,l] at z
    omega
  have u := sum_le_sum two
  have v := sum_le_sum one
  rw [sum_const,smul_eq_mul,←degreeSum131 P D (fun p B => p ∈ B.pts)] at u
  rw [sum_const,smul_eq_mul] at v
  have k := u.trans v
  have eq : D.card = F.card - (W).card := card_sdiff (show W ⊆ F from filter_subset _ _)
  change F.card ≤ (W).card + 2
  omega

include h s t in
theorem pair132 (br : B ∈ W) (bp : p ∈ block97 x B) (bq : q ∈ block97 x B) (n : p ≠ q) :
    rich127 C x L B p ∨ rich127 C x L B q := by
  by_contra no
  obtain ⟨l,r⟩ := mem_filter.mp br
  have bb := (mem_filter.mp l).1
  have get (y : V) (m : y ∈ block97 x B) (o : ¬rich127 C x L B y) :
      y ∈ (poor132 C x L).filter fun z => z ∈ B.pts := by
    obtain ⟨a,u⟩ := mem_inter.mp m
    refine mem_filter.mpr ⟨mem_filter.mpr ⟨a,?_⟩,u⟩
    have sub : (L.filter fun D => y ∈ D.pts).erase B ⊆ bad128 C x L y := by
      intro D d
      obtain ⟨ne,e⟩ := mem_erase.mp d
      obtain ⟨k,j⟩ := mem_filter.mp e
      exact mem_filter.mpr ⟨mem_sdiff.mpr ⟨k,fun i => o ⟨D,i,ne.symm,j⟩⟩,j⟩
    have c := card_le_card sub
    rw [card_erase_of_mem (mem_filter.mpr ⟨bb,u⟩),pencil101 h s t a] at c
    exact c
  exact n (card_le_one.mp r _ (get p bp (fun i => no (.inl i))) _ (get q bq (fun i => no (.inr i))))

include h s t b g in
theorem involution132 (dense : B ∈ W)
    {f : V → V} (a : perm110 C x L B A f) (m : ∀ z ∈ block97 x B, f z ∈ block97 x B)
    (i : Set.InjOn f ↑(block97 x B)) (p' : p ∈ block97 x B) : f (f p) = p := by
  have step (v : V) (u : v ∈ block97 x B) : Dir111 C x L B A (f v) v :=
    ⟨b,g,m v u,u,a v u⟩
  have rev (v : V) (u : v ∈ block97 x B) (l : rich127 C x L B v)
      (r : rich127 C x L B (f v)) : f (f v) = v :=
    (law110 h s t b g (m v u) (m v u) (a _ (m v u)) (flip127 h s t (step v u) r l).code).mp rfl
  have nxt (v : V) (u : v ∈ block97 x B) (o : ¬rich127 C x L B v) : f (f v) = v := by
    by_contra n
    have r := (pair132 h s t dense u (m v u) ((step v u).diff h s)).resolve_left o
    have l := (pair132 h s t dense u (m _ (m v u)) (Ne.symm n)).resolve_left o
    exact n (i (m _ (m v u)) u (rev _ (m v u) r l))
  by_cases l : rich127 C x L B p
  · by_cases r : rich127 C x L B (f p)
    · exact rev _ p' l r
    exact i (m _ (m p p')) p' (nxt _ (m p p') r)
  exact nxt _ p' l
variable (dense : B ∈ reg132 C x L)
include h s t b g dense in
theorem rev132 (pp : p ∈ block97 x B) : μ B A (μ B A p) = p :=
  involution132 h s t b g dense
    (fun _ m => (mateDir128 h s t b g m).code)
    (fun _ m => (mateDir128 h s t b g m).atP)
    (fun _ m _ n => (law110 h s t b g m n (mateDir128 h s t b g m).code
      (mateDir128 h s t b g n).code).mpr) pp

#print axioms regular132
#print axioms involution132
#print axioms rev132

end Shortcuts.Horizon.Trade
