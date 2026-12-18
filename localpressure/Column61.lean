import Block61
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace Shortcuts.Horizon.Split
open Finset Matrix
variable {V : Type} [Fintype V] [DecidableEq V] {G : Net V} {b : ℕ} (s : Split G b)
variable {r a c x y : V}

theorem rectangle (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c)
    (hy : y ∈ branch G r a) :
    ∃ f : V → V, let U := (s.C y).image f
                 U ⊆ branch G r c ∧ U.card = s.d ∧ Set.InjOn f ↑(s.C y) ∧
                 ∀ w ∈ s.C y, ∀ z ∈ branch G r c,
                 s.D z w = (if z ∈ U then (b:ℚ) else 0) -
                           (if z ∈ s.C (f w) then (b:ℚ) else 0) := by
  have sub : s.C y ⊆ branch G r a := by rw [← h.fiber_eq ha hy,←rt];exact s.sub _
  have pick (u : V) : ∃ v, u ∈ branch G r a → v ∈ branch G r c ∧ v ∈ G.N u := by
    by_cases m : u ∈ branch G r a
    · obtain ⟨v,p,_⟩ := h.mate ha hc ac m
      exact ⟨v,fun _=>p⟩
    exact ⟨u,fun i => (m i).elim⟩
  choose f hf using pick
  have inj : Set.InjOn f ↑(s.C y) := by
    intro w hw z hz eq
    have i := hf w (sub hw)
    have j := hf z (sub hz)
    rw [←eq] at j
    exact (h.mate hc ha ac.symm i.1).unique ⟨sub hw,G.sym i.2⟩ ⟨sub hz,G.sym j.2⟩
  have yy : y ∈ s.B y := by rw [rt,h.fiber_eq ha hy];exact hy
  refine ⟨f,image_subset_iff.mpr (fun w hw => (hf w (sub hw)).1),?_,inj,?_⟩
  · rw [card_image_of_injOn inj,s.C_card yy]
  intro w hw z hz
  obtain ⟨u,⟨hu,uz⟩,_⟩ := h.mate hc ha ac.symm hz
  have i := hf w (sub hw)
  have m : z ∈ (s.C y).image f ↔ u ∈ s.C y := by
    constructor
    · intro p
      obtain ⟨j,t,rfl⟩ := mem_image.mp p
      have e := (h.mate hc ha ac.symm hz).unique ⟨hu,uz⟩ ⟨sub t,G.sym (hf j (sub t)).2⟩
      exact e.symm ▸ t
    · intro p
      exact mem_image.mpr ⟨u,p,(h.mate ha hc ac hu).unique (hf u hu) ⟨hz,G.sym uz⟩⟩
  unfold D
  rw [s.mate_formula h rt hc ha ac.symm hz (sub hw) i.1 i.2 hu uz, s.C_eq hw]
  simp only [m,s.C_symm (f w) z]

theorem pos_each (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c)
    (hy : y ∈ branch G r a) (hx : x ∈ branch G r c) (ne : s.D x y ≠ 0)
    (w : V) (hw : w ∈ s.C y) : ∃ z ∈ branch G r c, 0 < s.D z w := by
  obtain ⟨f,m,n,_,e⟩ := s.rectangle h rt ha hc ac hy
  have yy : y ∈ s.B y := by rw [rt,h.fiber_eq ha hy];exact hy
  have yy' := s.C_self yy
  have p : f w ∈ branch G r c := m (mem_image_of_mem f hw)
  have t : f w ∈ s.B (f w) := by rw [rt,h.fiber_eq hc p];exact p
  by_contra! neg
  have sub : (s.C y).image f ⊆ s.C (f w) := by
    intro z hz
    by_contra j
    have i := neg z (m hz)
    rw [e w hw z (m hz),if_pos hz,if_neg j,sub_zero] at i
    have i' : b ≤ 0 := by exact_mod_cast i
    have := s.lo
    omega
  have eq := eq_of_subset_of_card_le sub (by rw [n,s.C_card t])
  have q : f y ∈ s.C (f w) := sub (mem_image_of_mem f yy')
  apply ne
  rw [e y yy' x hx,eq,s.C_eq q,sub_self]

def loss (r c y : V) := ((branch G r c).filter (fun x=>s.D x y < 0)).card

theorem loss_sum (h : Moore G 57) (rt : s.Rooted r)
    (ha : a ∈ G.N r) (hc : c ∈ G.N r) (ac : a ≠ c)
    (hy : y ∈ branch G r a) (q : ℕ) :
    (∑ w ∈ s.C y, s.loss r c w) + (2*q+1)*s.d ≤ s.d*s.d + b*q*(q+1) := by
  obtain ⟨f,m,n,inj,e⟩ := s.rectangle h rt ha hc ac hy
  have k := s.average _ _ m (fun z hz => (rt z).trans (h.fiber_eq hc hz)) n (h.branch_card hc) q
  apply le_trans _ k
  rw [sum_image inj]
  apply Nat.add_le_add_right
  apply sum_le_sum
  intro w hw
  apply card_le_card
  intro z hz
  obtain ⟨i,t⟩ := mem_filter.mp hz
  rw [e w hw z i] at t
  apply mem_sdiff.mpr
  have : (0:ℚ) ≤ b := by positivity
  split_ifs at t <;> first | constructor <;> assumption | linarith
#print axioms rectangle
#print axioms pos_each
#print axioms loss_sum
end Shortcuts.Horizon.Split
