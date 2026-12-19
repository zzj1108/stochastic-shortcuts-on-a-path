import ExclusionMain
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

noncomputable def fan139 (C : Large G) (M : Finset (Large G)) (B : Large G) :=
  M.filter (fun A => C ≠ A ∧ dist B A = 57)

theorem equality139 (h : Moore G 57) (M : Finset (Large G)) (r : RadiusTwo C M)
    (closed : ∀ T, dist C T = 57 → T ∈ M) (sz : M.card = 441) :
    (neighbors100 C M).card = 55 ∧ (∃ x, Family97 C x (neighbors100 C M)) ∧
    (∀ B ∈ neighbors100 C M, (fan139 C M B).card = 7) ∧
    ((neighbors100 C M).biUnion (fan139 C M)).card = 385 := by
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
  have deg := degree80 L h a
  have kn : K.Nonempty := by
    by_contra o
    rw [not_nonempty_iff_eq_empty.mp o] at u a1 a2
    simp only [sum_empty] at u
    omega
  obtain ⟨B,m⟩ := kn
  have adj := a B (kl m)
  have low := (gap100 h L a (fun T d => mem_filter.mpr ⟨closed T d,d⟩) (b B m)).resolve_right
    (fun z => by have := radius138 h M r z; omega)
  have two : 1 < K.card := by
    by_contra! o
    have eq : K = {B} := eq_singleton_iff_unique_mem.mpr
      ⟨m,fun Y p => card_le_one.mp o Y p B m⟩
    have v : ∀ Y ∈ insert C (f B), dist B Y = 57 := by
      intro Y y
      rcases mem_insert.mp y with rfl|z
      · exact (sym B Y).trans adj
      exact e B m Y z
    have top := degree80 _ h v
    have pair := edge96 h adj L _ a v
    rw [card_insert_of_not_mem (c B m)] at pair top
    rw [eq] at u a1 a2
    rw [sum_singleton] at u
    omega
  obtain ⟨D,d,E,l,de⟩ := one_lt_card.mp two
  have bound (U : Large G) (p : U ∈ K) : (f U).card ≤ 7 := by
    by_cases q : U=D
    · exact inner88 h (b U p).1 (b E l) (q.symm ▸ de) _ (e U p) (c U p)
    exact inner88 h (b U p).1 (b D d) q _ (e U p) (c U p)
  have v := sum_le_sum bound
  have eq : (∑ U ∈ K, (f U).card) = ∑ _U ∈ K, (7:ℕ) := by
    rw [sum_const,smul_eq_mul] at v ⊢
    omega
  have sharp := (sum_eq_sum_iff_of_le bound).mp eq
  rw [sum_const,smul_eq_mul] at v
  have z : K = L := eq_of_subset_of_card_le kl (by omega)
  obtain ⟨bc,A,ab,n⟩ := b B m
  obtain ⟨y,p⟩ := card_pos.mp (show 0 < (pin C B A).card by rw [single84 h bc ab n];decide)
  have fam : Family97 C y L := ⟨(mem_inter.mp p).1,a,fun T k => allDelete95 h bc ab n p (a T k)⟩
  refine ⟨show L.card = 55 by omega,⟨y,fam⟩,?_,?_⟩
  · rw [z] at sharp
    exact sharp
  change (L.biUnion f).card = 385
  rw [←z]
  omega
#print axioms equality139

end Shortcuts.Horizon.Trade
