import PackingLimitMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
def neighbors100 (C : Large G) (M : Finset (Large G)) :=
  M.filter (fun B => dist C B = 57)

theorem gap100 (h : Moore G 57) (L : Finset (Large G))
    (adj : ∀ D ∈ L, dist C D = 57) (allD : ∀ D, dist C D = 57 → D ∈ L)
    (r : extends88 C B) : L.card ≤ 55 ∨ L.card = 57 := by
  have top := degree95 h L adj r
  by_cases t : L.card=56
  · obtain ⟨b,A,a,n⟩ := r
    obtain ⟨x,p⟩ := card_pos.mp (show 0 < (pin C B A).card by
      rw [single84 h b a n]; decide)
    have fam : Family97 C x L := ⟨(mem_inter.mp p).1,adj,
      fun D u => allDelete95 h b a n p (adj D u)⟩
    obtain ⟨D,o,d,_⟩ := fam.complete99 h t
    exact False.elim (o (allD D d))
  omega

theorem layers100 (h : Moore G 57) (L K : Finset (Large G))
    (f : Large G → Finset (Large G)) (adj : ∀ B ∈ L, dist C B = 57)
    (allD : ∀ D, dist C D = 57 → D ∈ L) (sub : K ⊆ L)
    (arms : ∀ B ∈ K, extends88 C B)
    (away : ∀ B ∈ K, C ∉ f B) (nextStep : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57) :
    1 + L.card + (K.biUnion f).card ≤ 457 ∧
    (441 < 1 + L.card + (K.biUnion f).card → L.card = 57) := by
  classical
  have u : (K.biUnion f).card ≤ ∑ B ∈ K, (f B).card := card_biUnion_le
  by_cases k : K.Nonempty
  · obtain ⟨B,t⟩ := k
    obtain ⟨b,A,a,ne⟩ := arms B t
    have v := gap100 h L adj allD (show extends88 C B from ⟨b,A,a,ne⟩)
    have kl := card_le_card sub
    by_cases m : 1 < K.card
    · obtain ⟨D,d,E,e,de⟩ := one_lt_card.mp m
      have s (U : Large G) (p : U ∈ K) : (f U).card ≤ 7 := by
        by_cases q : U=D
        · exact inner88 h (arms U p).1 (arms E e) (q.symm ▸ de) _ (nextStep U p) (away U p)
        exact inner88 h (arms U p).1 (arms D d) q _ (nextStep U p) (away U p)
      have l := sum_le_sum s
      rw [sum_const,smul_eq_mul] at l
      have c := arms89 h K arms
      omega
    · have r : ∀ Y ∈ insert C (f B), dist B Y = 57 := by
        intro Y y
        rcases mem_insert.mp y with rfl|z
        · exact (sym B Y).trans b
        exact nextStep B t Y z
      have top := degree80 _ h r
      have pair := edge96 h b L _ adj r
      rw [card_insert_of_not_mem (away B t)] at pair
      rw [card_insert_of_not_mem (away B t)] at top
      have eq : K = {B} := eq_singleton_iff_unique_mem.mpr
        ⟨t,fun Y p => card_le_one.mp (by omega : K.card ≤ 1) Y p B t⟩
      rw [eq] at u ⊢
      simp only [sum_singleton] at u
      omega
  · have a := degree80 L h adj
    rw [not_nonempty_iff_eq_empty.mp k] at u ⊢
    simp only [sum_empty] at u
    omega

theorem radius100 (h : Moore G 57) (M : Finset (Large G)) (r : RadiusTwo C M) :
    (∀ T, dist C T = 57 → T ∈ M) →
    M.card ≤ 457 ∧ (441 < M.card → (neighbors100 C M).card=57) := by
  classical
  intro closed
  let L := M.filter (fun B => dist C B = 57)
  let K := L.filter (extends88 C)
  let f := fun B : Large G => M.filter (fun A => C ≠ A ∧ dist B A = 57)
  have a : ∀ B ∈ L, dist C B = 57 := fun _ p => (mem_filter.mp p).2
  have b : ∀ B ∈ K, extends88 C B := fun _ p => (mem_filter.mp p).2
  have c : ∀ B ∈ K, C ∉ f B := fun _ _ p => (mem_filter.mp p).2.1 rfl
  have e : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57 := fun _ _ _ p => (mem_filter.mp p).2.2
  have top := layers100 h L K f a (fun T d => mem_filter.mpr ⟨closed T d,d⟩) (filter_subset _ _) b c e
  have sub : M ⊆ ({C} ∪ L) ∪ K.biUnion f := by
    intro A t
    by_cases q : A=C
    · exact mem_union_left _ (mem_union_left _ (mem_singleton.mpr q))
    rcases (r A t).resolve_left q with i|⟨B,u,v,w⟩
    · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨t,i⟩))
    exact mem_union_right _ (mem_biUnion.mpr ⟨B,mem_filter.mpr
      ⟨mem_filter.mpr ⟨u,v⟩,v,A,w,Ne.symm q⟩,mem_filter.mpr ⟨t,Ne.symm q,w⟩⟩)
  have a1 := card_le_card sub
  have a2 := card_union_le ({C} ∪ L) (K.biUnion f)
  have a3 := card_union_le {C} L
  rw [card_singleton] at a3
  change M.card ≤ 457 ∧ (441 < M.card → L.card=57)
  omega
theorem component100 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) : M.card ≤ 457 ∧
    (441 < M.card → ∃ C ∈ M, (neighbors100 C M).card=57) := by
  by_cases m : M.Nonempty
  · obtain ⟨C,c,no⟩ := center90 h M m closed
    suffices r : RadiusTwo C M by
      have t := radius100 h M r (closed C c)
      exact ⟨t.1,fun p => ⟨C,c,t.2 p⟩⟩
    intro A a
    obtain ⟨n,w⟩ := conn C c A a
    clear a
    induction w with
    | start => exact Or.inl rfl
    | @step _ B T _ e ih =>
      rcases ih with rfl|p|⟨U,u,p,q⟩
      · exact Or.inr (Or.inl e)
      · exact Or.inr (Or.inr ⟨B,closed C c B p,p,e⟩)
      by_cases i : C=B
      · rw [i] at *
        exact Or.inr (Or.inl e)
      by_cases j : U=T
      · exact Or.inr (Or.inl (j ▸ p))
      exact (no U B T ⟨p,q,e,i,j⟩).elim
  rw [not_nonempty_iff_eq_empty.mp m]; simp
#print axioms gap100
#print axioms layers100
#print axioms radius100
#print axioms component100
end Shortcuts.Horizon.Trade
