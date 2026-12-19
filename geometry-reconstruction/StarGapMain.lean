import FrontierMain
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
def Hub152 (C : Large G) (M : Finset (Large G)) :=
  C ∈ M ∧ ∀ A ∈ M, A ≠ C → dist C A = 57

theorem hub152 (h : Moore G 57) (M : Finset (Large G)) (c0 : C ∈ M) (r : RadiusTwo C M)
    (closed : ∀ T, dist C T = 57 → T ∈ M) (sz : 400 ≤ M.card) :
    ∃ B, Hub152 B M := by
  classical
  let L := M.filter (fun B => dist C B = 57)
  let K := L.filter (extends88 C)
  let f := fun B : Large G => M.filter (fun A => C ≠ A ∧ dist B A = 57)
  have a : ∀ B ∈ L, dist C B = 57 := fun _ p => (mem_filter.mp p).2
  have b : ∀ B ∈ K, extends88 C B := fun _ p => (mem_filter.mp p).2
  have c : ∀ B ∈ K, C ∉ f B := fun _ _ p => (mem_filter.mp p).2.1 rfl
  have e : ∀ B ∈ K, ∀ A ∈ f B, dist B A = 57 := fun _ _ _ p => (mem_filter.mp p).2.2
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

  have u : (K.biUnion f).card ≤ ∑ B ∈ K, (f B).card := card_biUnion_le
  have kl : K ⊆ L := filter_subset _ _
  have count := card_le_card kl
  by_cases kn : K.Nonempty
  swap
  · refine ⟨C,c0,?_⟩
    rw [not_nonempty_iff_eq_empty.mp kn] at sub; simp at sub
    intro A a' n'
    exact (mem_filter.mp ((mem_union.mp (sub a')).resolve_left (fun i => n' (mem_singleton.mp i)))).2
  obtain ⟨B,m⟩ := kn
  have adj := a B (kl m)
  obtain ⟨bc,A,ab,n⟩ := b B m
  obtain ⟨y,p⟩ := card_pos.mp (show 0 < (pin C B A).card by rw [single84 h bc ab n];decide)
  have fam : Family97 C y L := ⟨(mem_inter.mp p).1,a,fun T k => allDelete95 h bc ab n p (a T k)⟩
  rcases dichotomy148 h fam (fun T d => mem_filter.mpr ⟨closed T d,d⟩) with low|full
  swap
  · exact False.elim (by have := radius151 h M r full;omega)
  by_cases o : K.card ≤ 1
  ·
    have eq : K = {B} := eq_singleton_iff_unique_mem.mpr
      ⟨m,fun Y p => card_le_one.mp o Y p B m⟩
    have v : ∀ Y ∈ insert C (f B), dist B Y = 57 := by
      intro Y y
      rcases mem_insert.mp y with rfl|z
      · exact (sym B Y).trans adj
      exact e B m Y z
    have top := degree80 _ h v
    have more : 1 < L.card → (insert C (f B)).card ≤ 57 := by
      intro q
      obtain ⟨D,d,i⟩ := exists_mem_ne q B
      exact degree95 h _ v (show extends88 B C from ⟨(sym B C).trans adj,D,a D d,i.symm⟩)

    rw [card_insert_of_not_mem (c B m)] at more top
    rw [eq] at u a1 a2
    rw [sum_singleton] at u
    have one : L.card ≤ 1 := by omega
    refine ⟨B,(mem_filter.mp (kl m)).1,?_⟩
    have lb : L = {B} := eq_singleton_iff_unique_mem.mpr
      ⟨kl m,fun Y p => card_le_one.mp one Y p B (kl m)⟩
    rw [eq,lb, singleton_biUnion] at sub
    intro A a' n'
    rcases mem_union.mp (sub a') with z|z
    · rcases mem_union.mp z with j|j
      · rw [mem_singleton.mp j];exact (sym B C).trans adj
      exact (n' (mem_singleton.mp j)).elim
    exact (mem_filter.mp z).2.2
  obtain ⟨D,d,E,l,de⟩ := one_lt_card.mp (Nat.lt_of_not_ge o)
  have bound (U : Large G) (p : U ∈ K) : (f U).card ≤ 7 := by
    by_cases q : U=D
    · exact inner88 h (b U p).1 (b E l) (q.symm ▸ de) _ (e U p) (c U p)
    exact inner88 h (b U p).1 (b D d) q _ (e U p) (c U p)
  have v := sum_le_sum bound
  rw [sum_const,smul_eq_mul] at v
  omega

theorem star152 (h : Moore G 57) (M : Finset (Large G))
    (closed : ∀ S ∈ M, ∀ T, dist S T = 57 → T ∈ M)
    (conn : ∀ S ∈ M, ∀ T ∈ M, ∃ n, Walk S n T) (sz : 400 ≤ M.card) :
    ∃ B, Hub152 B M ∧ ∀ A ∈ M, A ≠ B → ∀ D, dist A D = 57 → D = B := by
  obtain ⟨C,c,no⟩ := center90 h M (card_pos.mp (by omega)) closed
  have r : RadiusTwo C M := by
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
  obtain ⟨B,b⟩ := hub152 h M c r (closed C c) sz
  refine ⟨B,b,?_⟩
  intro A a n D d
  by_contra ne
  have l := degree95 h (M.erase B) (fun T m => b.2 T (mem_erase.mp m).2 (mem_erase.mp m).1)
    (show extends88 B A from ⟨b.2 A a n,D,d,Ne.symm ne⟩)
  rw [card_erase_of_mem b.1] at l
  omega
#print axioms hub152
#print axioms star152

end Shortcuts.Horizon.Trade
