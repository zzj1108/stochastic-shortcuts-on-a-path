import Incidence50

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Shortcuts.Horizon
open Finset

variable {V : Type} [DecidableEq V] {G : Net V} {k : ℕ} {F : Finset (V × V)}

/-- A matching is specified without reference to any orientation of its edges. -/
def isMatching (F : Finset (V × V)) : Prop :=
  ∀ x, ∀ e ∈ F, ∀ f ∈ F, touches e x → touches f x → e = f

theorem Clean.matching_iff (c : Clean G F) (h : Moore G k) :
    spreadOut (live G F) k ↔ isMatching F := by
  unfold spreadOut
  simp_rw [c.incidence h, card_le_one]
  constructor
  · intro t x e pe f pf a b
    exact t x e (mem_filter.mpr ⟨pe,a⟩) f (mem_filter.mpr ⟨pf,b⟩)
  · intro t x e pe f pf
    obtain ⟨i,a⟩ := mem_filter.mp pe
    obtain ⟨j,b⟩ := mem_filter.mp pf
    exact t x e i f j a b

theorem Moore.metric_after (h : Moore G k) (hm : F.card < k) :
    ExactMetric (live G F).E (code G (live G F)) where
  self x := by simp [code]
  step x z edge y := (h.distances hm x y).2 _ (.cons edge (h.distances hm z y).1)
  attain x y := (h.distances hm x y).1

theorem Moore.metric_before (h : Moore G k) (hp : 0 < k) :
    ExactMetric G.E (code G G) := by
  have e : live G ∅ = G := by cases G; simp [live]
  simpa only [e] using h.metric_after (F := ∅) (by simpa using hp)

variable [Fintype V]

/-- The sum is over ordered pairs of distinct vertices. -/
def increase (G : Net V) (F : Finset (V × V)) : ℕ :=
  ∑ x, ∑ y ∈ others x, (code G (live G F) x y - code G G x y)

/-- In the distance range, summing pairwise increases is also a difference
of total distances. This formulation avoids implicit truncated subtraction. -/
theorem Moore.increase_sum (h : Moore G k) (hm : F.card < k) :
    increase G F + (∑ x, ∑ y ∈ others x, code G G x y) =
      ∑ x, ∑ y ∈ others x, code G (live G F) x y := by
  unfold increase
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  rw [← sum_add_distrib]
  apply sum_congr rfl
  intro y _
  apply Nat.sub_add_cancel
  exact (h.metric_before (by omega)).lower
    (((h.metric_after hm).attain x y).mapEdges (fun i _ a => live_sub G F i a))

theorem Moore.layers (h : Moore G k) (F : Finset (V × V)) :
    increase G F = countD G (live G F) 3 + 3 * countD G (live G F) 4 := by
  unfold increase countD
  simp only [mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y p
  have a := (mem_erase.mp p).1.symm
  have b := h.unique x y a
  by_cases q : y ∈ (live G F).N x
  · simp [code,a,q,live_sub G F x q]
  simp only [code,if_neg a,if_neg q,b]
  split_ifs <;> norm_num at *

theorem Clean.cost (c : Clean G F) (h : Moore G k) :
    increase G F + energy (live G F) k = 4 * (k+1) * F.card := by
  have u := live_sub G F
  obtain ⟨a,_,b,_⟩ := h.histogram u
  have t := h.reach_loss u
  rw [c.total h] at a t
  rw [h.layers]
  linarith only [a,b,t]

#print axioms Clean.matching_iff
#print axioms Moore.metric_after
#print axioms Moore.metric_before
#print axioms Moore.increase_sum
#print axioms Moore.layers
#print axioms Clean.cost
end Shortcuts.Horizon
