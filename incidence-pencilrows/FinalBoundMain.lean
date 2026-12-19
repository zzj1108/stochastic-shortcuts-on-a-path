import PencilCapMain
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
include h s t in
theorem recover120 (m : B ∈ L) (step : dist B A = 57) (n : C ≠ A) :
    Arm107 C x B A := by
  obtain ⟨y,p'⟩ := card_pos.mp (show 0 < (pin C B A).card by
    rw [single84 h (s.tight B m) step n]; decide)
  have eq : y = x := by
    by_contra no
    have f := freq103 h s t (mem_inter.mp p').1 no
    have a : L.filter (fun D => y ∉ D.pts) = L :=
      filter_eq_self.mpr fun D r => allDelete95 h (s.tight B m) step n p' (s.tight D r)
    rw [a,t] at f
    contradiction
  subst y
  exact ⟨step,n,(mem_sdiff.mp (mem_inter.mp p').2).1⟩

include h s t in
theorem layers120 (ch : Charts119 G x L) (K : Finset (Large G))
    (f : Large G → Finset (Large G)) (sub : K ⊆ L)
    (away : ∀ B ∈ K, C ∉ f B) (nextStep : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57) :
    1 + L.card + (K.biUnion f).card ≤ 408 := by
  classical
  have bound (B : Large G) (m : B ∈ K) :
      (f B).card ≤ 6 + if B ∈ full119 C x L then 1 else 0 := by
    have v : ∀ Y ∈ insert C (f B), dist B Y = 57 := by
      intro Y a
      rcases mem_insert.mp a with rfl|z
      · exact (sym B Y).trans (s.tight B (sub m))
      exact nextStep B m Y z
    have u := edge96 h (s.tight B (sub m)) L _ s.tight v
    rw [card_insert_of_not_mem (away B m)] at u
    by_cases j : (f B).card = 7
    · have l : Full115 C x B := ⟨f B,j,fun A r => recover120 h s t (sub m)
        (nextStep B m A r) (fun e => away B m (e.symm ▸ r))⟩
      rw [if_pos (show B ∈ full119 C x L from mem_filter.mpr ⟨sub m,l⟩)]
      omega
    split <;> omega
  have a := sum_le_sum bound
  rw [sum_add_distrib,sum_const,smul_eq_mul,sum_boole,Nat.cast_id] at a
  have u : (K.filter fun B => B ∈ full119 C x L) ⊆ full119 C x L := fun _ m => (mem_filter.mp m).2
  have z := (card_le_card u).trans (cap119 h s t ch)
  have r := card_le_card sub
  have j : (K.biUnion f).card ≤ ∑ B ∈ K, (f B).card := card_biUnion_le
  omega

theorem radius120 (h : Moore G 57) (M : Finset (Large G)) (charts : ∀ y, (neighbors100 C M).card = 57 → Family97 C y (neighbors100 C M) → Charts119 G y (neighbors100 C M)) (r : RadiusTwo C M) :
    (∀ T, dist C T = 57 → T ∈ M) →
    M.card ≤ 441 ∧ ((neighbors100 C M).card=57 → M.card ≤ 408) := by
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
  have tight : L.card=57 → 1 + L.card + (K.biUnion f).card ≤ 408 := by
    intro sz
    by_cases k : K.Nonempty
    · obtain ⟨B,p⟩ := k
      obtain ⟨bc,A,ab,n⟩ := b B p
      obtain ⟨y,m⟩ := card_pos.mp (show 0 < (pin C B A).card by rw [single84 h bc ab n]; decide)
      have fam : Family97 C y L := ⟨(mem_inter.mp m).1,a,fun D u => allDelete95 h bc ab n m (a D u)⟩
      exact layers120 h fam sz (charts y sz fam) K f (filter_subset _ _) c e
    rw [not_nonempty_iff_eq_empty.mp k,sz]; simp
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
  change M.card ≤ 441 ∧ (L.card=57 → M.card ≤ 408)
  omega
theorem component120 (h : Moore G 57) (M : Finset (Large G))
    (charts : ∀ C ∈ M, ∀ y, (neighbors100 C M).card = 57 → Family97 C y (neighbors100 C M) → Charts119 G y (neighbors100 C M))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) : M.card ≤ 441 := by
  by_cases m : M.Nonempty
  · obtain ⟨C,c,no⟩ := center90 h M m closed
    suffices r : RadiusTwo C M by
      exact (radius120 h M (charts C c) r (closed C c)).1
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

#print axioms recover120
#print axioms layers120
#print axioms radius120
#print axioms component120

end Shortcuts.Horizon.Trade
