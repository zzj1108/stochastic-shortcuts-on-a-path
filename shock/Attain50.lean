import Incidence50
set_option autoImplicit false
namespace Shortcuts.Horizon
open Finset
variable {V : Type} [DecidableEq V] [Nonempty V] {G : Net V} {k m : ℕ}

/-- Any prescribed number of incident edges up to the degree can be chosen. -/
theorem Moore.star_witness (h : Moore G k) (hm : m ≤ k) :
    ∃ F : Finset (V × V), Clean G F ∧ F.card = m ∧ star F := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (s := G.N x)
    (show m ≤ (G.N x).card by rw [h.deg]; exact hm)
  let edge (a : V) := (x,a)
  refine ⟨S.image edge, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    refine ⟨sub ha, ?_⟩
    intro rev
    obtain ⟨b, _, hb⟩ := mem_image.mp rev
    have eq : x = a := congrArg Prod.fst hb
    exact G.loop x (eq.symm ▸ sub ha)
  · exact (card_image_of_injective _ (show Function.Injective edge from
      fun _ _ eq => congrArg Prod.snd eq)).trans size
  · refine ⟨x, ?_⟩
    intro e he
    obtain ⟨a, _, rfl⟩ := mem_image.mp he
    exact .inl rfl

/-- Extend one edge outwards from each selected neighbor of a root.
Triangle exclusion separates the two layers. Uniqueness of the middle
vertex on a two-step route prevents collisions in the outer layer. -/
theorem Moore.matching_witness (h : Moore G k) (hk : 2 ≤ k) (hm : m ≤ k) :
    ∃ F : Finset (V × V), Clean G F ∧ F.card = m ∧ spreadOut (live G F) k := by
  obtain ⟨x⟩ := ‹Nonempty V›
  obtain ⟨S, sub, size⟩ := exists_subset_card_eq (s := G.N x)
    (show m ≤ (G.N x).card by rw [h.deg]; exact hm)
  have step (a : V) : ∃ b, b ∈ G.N a ∧ b ≠ x :=
    exists_ne_of_one_lt_card (by rw [h.deg]; exact hk) x
  choose next hn away using step
  have outer (a : V) (ha : a ∈ S) : next a ∉ G.N x :=
    fun ha' => h.triangle (sub ha) ha' (hn a)
  have inj (a b : V) (ha : a ∈ S) (hb : b ∈ S) (eq : next a = next b) : a = b :=
    h.only (away a).symm (sub ha) (G.sym (hn a)) (sub hb) (G.sym (eq.symm ▸ hn b))
  let edge (a : V) := (a,next a)
  let F := S.image edge
  have clean : Clean G F := by
    intro e he
    obtain ⟨a, ha, rfl⟩ := mem_image.mp he
    refine ⟨hn a, ?_⟩
    intro rev
    obtain ⟨b, hb, eq⟩ := mem_image.mp rev
    have cross : b = next a := congrArg Prod.fst eq
    exact outer a ha (cross ▸ sub hb)
  refine ⟨F, clean, ?_, ?_⟩
  · exact (card_image_of_injective _ (show Function.Injective edge from
      fun _ _ eq => congrArg Prod.fst eq)).trans size
  · intro z
    rw [clean.incidence h, card_le_one]
    intro e he f hf
    obtain ⟨pe, te⟩ := mem_filter.mp he
    obtain ⟨pf, tf⟩ := mem_filter.mp hf
    obtain ⟨a, ha, rfl⟩ := mem_image.mp pe
    obtain ⟨b, hb, rfl⟩ := mem_image.mp pf
    change a = z ∨ next a = z at te
    change b = z ∨ next b = z at tf
    rcases te with u | u <;> rcases tf with v | v
    · exact congrArg edge (u.trans v.symm)
    · exact (outer b hb ((u.trans v.symm) ▸ sub ha)).elim
    · exact (outer a ha ((v.trans u.symm) ▸ sub hb)).elim
    · exact congrArg edge (inj a b ha hb (u.trans v.symm))
#print axioms Moore.star_witness
#print axioms Moore.matching_witness
end Shortcuts.Horizon
