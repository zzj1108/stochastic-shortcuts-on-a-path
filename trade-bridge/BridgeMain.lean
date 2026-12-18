import CeilingMain
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Trade
open Finset Design Overlap
variable {V : Type} [DecidableEq V] {G : Net V} {S T R U : Large G}
variable [Fintype V] [Nonempty V]
variable {A B C D E F : Large G} {x y z : V}
open scoped Classical
theorem layers90 (h : Moore G 57) (L K : Finset (Large G))
    (f : Large G → Finset (Large G)) (adj : ∀ B ∈ L, dist C B = 57)
    (arms : ∀ B ∈ K, extends88 C B)
    (away : ∀ B ∈ K, C ∉ f B) (nextStep : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57) :
    1 + L.card + (K.biUnion f).card ≤ 763 := by
  classical
  have u : (K.biUnion f).card ≤ ∑ B ∈ K, (f B).card := card_biUnion_le
  by_cases k : K.Nonempty
  · obtain ⟨B,t⟩ := k
    obtain ⟨b,A,a,ne⟩ := arms B t
    have v := branching80 L h adj b a ne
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

def RadiusTwo (C : Large G) (M : Finset (Large G)) :=
  ∀ A ∈ M, A = C ∨ dist C A = 57 ∨ ∃ B ∈ M, dist C B = 57 ∧ dist B A = 57

theorem radius90 (h : Moore G 57) (M : Finset (Large G)) (r : RadiusTwo C M) :
    M.card ≤ 763 := by
  classical
  let L := M.filter (fun B => dist C B = 57)
  let K := L.filter (extends88 C)
  let f := fun B : Large G => M.filter (fun A => C ≠ A ∧ dist B A = 57)
  have a : ∀ B ∈ L, dist C B = 57 := fun _ p => (mem_filter.mp p).2
  have b : ∀ B ∈ K, extends88 C B := fun _ p => (mem_filter.mp p).2
  have c : ∀ B ∈ K, C ∉ f B := fun _ _ p => (mem_filter.mp p).2.1 rfl
  have e : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57 := fun _ _ _ p => (mem_filter.mp p).2.2
  have top := layers90 h L K f a b c e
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
  omega
#print axioms layers90
#print axioms radius90

theorem center90 (h : Moore G 57) (M : Finset (Large G)) (m : M.Nonempty)
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M) :
    ∃ C ∈ M, ∀ B D E, Three C B D E → False := by
  classical
  by_contra! bad
  obtain ⟨A,a⟩ := m
  obtain ⟨B,C,D,s,_⟩ := bad A a
  have b := closed A a B s.ab
  obtain ⟨P,Q,R',t,_⟩ := bad B b
  have u : ∃ X, dist X B = 57 ∧ X ≠ P := by
    by_cases z : A=P
    · exact ⟨C,(sym C B).trans s.bc,by rw [←z]; exact s.ac.symm⟩
    exact ⟨A,s.ab,z⟩
  obtain ⟨X,x,n⟩ := u
  obtain ⟨I,J,K,v,_⟩ := bad P (closed B b P t.ab)
  have g : ∃ Y Z, dist Z Y = 57 ∧ dist Y P = 57 ∧ Z ≠ P ∧ Y ≠ I := by
    by_cases z : B=I
    · exact ⟨Q,R',(sym R' Q).trans t.cd,(sym Q P).trans t.bc,t.bd.symm,
        by rw [←z]; exact t.ac.symm⟩
    exact ⟨B,X,x,t.ab,n,z⟩
  obtain ⟨Y,Z,e,f,i,j⟩ := g
  exact noFive86 h (show Five Z Y P I J K from
    ⟨⟨⟨e,f,v.ab,i,j⟩,⟨f,v.ab,v.bc,j,v.ac⟩⟩,⟨⟨f,v.ab,v.bc,j,v.ac⟩,v⟩⟩)

theorem component90 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) : M.card ≤ 763 := by
  by_cases m : M.Nonempty
  · obtain ⟨C,c,no⟩ := center90 h M m closed
    apply radius90 h (C := C) M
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
#print axioms center90
#print axioms component90
end Shortcuts.Horizon.Trade
