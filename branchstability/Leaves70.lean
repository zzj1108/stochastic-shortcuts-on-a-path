import BalanceMain

set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace Shortcuts.Horizon.Split
open Finset
noncomputable section
variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {b : ℕ}
variable (s : Split G b) {r a c : V}

/-- The degree sum over any subset of the active branches loses at most
one per leaf relative to a baseline of two. -/
theorem leaf_budget70 (h : Moore G 57) (rt : s.Rooted r)
    (S : Finset V) (hs : S ⊆ s.active r) :
    2 * S.card ≤ (∑ i ∈ S, (s.broken r i).card) + (S.filter (fun i => s.degF r i = 1)).card := by
  have pt (i : V) (hi : i ∈ S) :
      2 ≤ (s.broken r i).card + (if s.degF r i = 1 then 1 else 0) := by
    have m := (s.degree_rule h rt (hs hi)).1
    unfold degF
    split <;> omega
  have t := sum_le_sum pt
  rw [sum_const,smul_eq_mul,sum_add_distrib,← sum_filter,sum_const,smul_eq_mul] at t
  omega

/-- A leaf has a parent in the complementary set of active nonleaves. -/
theorem leaf_parent70 (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ (s.active r).filter (fun i => s.degF r i = 1)) :
    ∃ c ∈ s.active r, 2 ≤ s.degF r c ∧ a ∈ s.leafset r c := by
  obtain ⟨act,g⟩ := mem_filter.mp ha
  obtain ⟨c,eq⟩ := card_eq_one.mp g
  have p : c ∈ s.broken r a := by simp [eq]
  exact ⟨c,s.neighbor_active h rt p,s.no_isolated h rt act p g,
    mem_filter.mpr ⟨s.active_sub r act,eq⟩⟩

/-- With at most one leaf at each parent, leaves inject into nonleaves. -/
theorem separate_parents70 (h : Moore G 57) (rt : s.Rooted r)
    (few : ∀ c ∈ s.active r, (s.leafset r c).card ≤ 1) :
    3*(s.active r).card ≤ 4*s.pairs r := by
  let L := (s.active r).filter (fun i => s.degF r i = 1)
  have incl : L ⊆ s.active r := filter_subset _ _
  have sub : L ⊆ (s.active r \ L).biUnion (s.leafset r) := by
    intro a ha
    obtain ⟨c,hc,high,leaf⟩ := s.leaf_parent70 h rt ha
    have nc : c ∉ L := by
      intro p
      have e := (mem_filter.mp p).2
      omega
    exact mem_biUnion.mpr ⟨c,mem_sdiff.mpr ⟨hc,nc⟩,leaf⟩
  have size : L.card ≤ (s.active r \ L).card := by
    calc
      _ ≤ ((s.active r \ L).biUnion (s.leafset r)).card := card_le_card sub
      _ ≤ ∑ c ∈ s.active r \ L, (s.leafset r c).card := card_biUnion_le
      _ ≤ ∑ _c ∈ s.active r \ L, 1 := sum_le_sum fun c hc => few c (mem_sdiff.mp hc).1
      _ = _ := by simp
  rw [card_sdiff incl] at size
  have total : 2*(s.active r).card ≤ s.ordered r + L.card :=
    s.leaf_budget70 h rt _ (Subset.refl _)
  rw [s.double_count h rt] at total
  omega

/-- For pairs as blocks, two leaves at one parent force all leaves there.
The parent's degree pays for all the leaves in the remaining branches. -/
theorem single_parent70 (h : Moore G 57) (rt : s.Rooted r) (small : s.d = 2)
    (hc : c ∈ s.active r) (many : 1 < (s.leafset r c).card) :
    (s.active r).card - 1 ≤ s.pairs r := by
  let S := (s.active r).erase c
  have ss : S ⊆ s.active r := erase_subset _ _
  have sub : S.filter (fun i => s.degF r i = 1) ⊆ s.broken r c := by
    intro j hj
    obtain ⟨i,g⟩ := mem_filter.mp hj
    obtain ⟨k,hk,_,leaf⟩ := s.leaf_parent70 h rt (mem_filter.mpr ⟨ss i,g⟩)
    have ck : c = k := by
      by_contra ne
      have t := s.leaf_limit h rt (s.active_sub r hc) (s.active_sub r hk) ne leaf
      omega
    subst k
    obtain ⟨nr,eq⟩ := mem_filter.mp leaf
    apply (s.reverse_edge nr (s.active_sub r hc)).mp
    simp [eq]
  have t := (s.leaf_budget70 h rt S ss).trans (Nat.add_le_add_left (card_le_card sub) _)
  have count : (∑ i ∈ S, (s.broken r i).card) + (s.broken r c).card = 2*s.pairs r :=
    (sum_erase_add (s.active r) (fun i => (s.broken r i).card) hc).trans (s.double_count h rt)
  rw [count,show S.card = (s.active r).card - 1 from card_erase_of_mem hc] at t
  omega

theorem pair_blocks70 (h : Moore G 57) (rt : s.Rooted r) (small : s.d = 2)
    (all : (s.active r).card = 57) : 43 ≤ s.pairs r := by
  by_cases few : ∀ c ∈ s.active r, (s.leafset r c).card ≤ 1
  · have t := s.separate_parents70 h rt few
    omega
  push_neg at few
  obtain ⟨c,hc,many⟩ := few
  have t := s.single_parent70 h rt small hc many
  omega

#print axioms leaf_budget70
#print axioms leaf_parent70
#print axioms separate_parents70
#print axioms single_parent70
#print axioms pair_blocks70
end
end Shortcuts.Horizon.Split
