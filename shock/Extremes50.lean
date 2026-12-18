import Distance50
import Gap50
import Attain50
import Broom50

set_option autoImplicit false
set_option maxHeartbeats 2500000

namespace Shortcuts.Horizon
open Finset

variable {V : Type} [DecidableEq V] [Fintype V] {G : Net V} {k m : ℕ}
variable {F : Finset (V × V)}

def low (k m : ℕ) := (4*k + 3 - m)*m
def high (k m : ℕ) := (4*k + 2)*m

theorem low_balance (hm : m < k) :
    low k m + m*(m+1) = 4*(k+1)*m := by
  have t : 4*k + 3 - m + m = 4*k + 3 := by omega
  unfold low
  linarith only [congrArg (fun x : ℕ => x * m) t]

/-- Exact correction to the minimum, in ordered pairs of disjoint edges. -/
theorem Clean.pair_formula (c : Clean G F) (h : Moore G k) (hm : F.card < k) :
    increase G F = low k F.card + ∑ e ∈ F, ∑ f ∈ F, apart e f := by
  have u := c.cost h
  have v := c.apart_count h
  have b := low_balance hm
  omega

theorem Clean.vertex_bound (c : Clean G F) (h : Moore G k) (hm : F.card < k) (x : V) :
    low k F.card + 2*((ends F x).card-1)*(F.card-(ends F x).card) ≤ increase G F := by
  have u := c.cost h
  have v := c.local_gap h x
  have b := low_balance hm
  omega

theorem Clean.next_bound (c : Clean G F) (h : Moore G k) (hm : F.card < k)
    (s : ¬star F) : low k F.card + 2*(F.card-2) ≤ increase G F := by
  have u := c.cost h
  have v := c.gap h s
  have b := low_balance hm
  omega

variable [Nonempty V]

/-- Both equality criteria include the cases of zero or one failure. -/
theorem Clean.extrema (c : Clean G F) (h : Moore G k) (hm : F.card < k) :
    low k F.card ≤ increase G F ∧ increase G F ≤ high k F.card ∧
    (increase G F = low k F.card ↔ star F) ∧
    (increase G F = high k F.card ↔ isMatching F) := by
  have u := c.cost h
  have v := (c.square h).1
  have b := low_balance hm
  have a := (moments (live G F) k).1
  have w : high k F.card + 2*F.card = 4*(k+1)*F.card := by unfold high; ring
  rw [← c.square_star h, ← c.matching_iff h, ← (moments (live G F) k).2.2.1, c.total h]
  rw [c.total h] at a
  omega

theorem Moore.attainment (h : Moore G k) (hk : 2 ≤ k) (hm : m < k) :
    (∃ F, Clean G F ∧ F.card = m ∧ increase G F = low k m) ∧
    (∃ F, Clean G F ∧ F.card = m ∧ increase G F = high k m) := by
  obtain ⟨A,c,i,s⟩ := h.star_witness hm.le
  obtain ⟨B,d,j,t⟩ := h.matching_witness hk hm.le
  refine ⟨⟨A,c,i,?_⟩,⟨B,d,j,?_⟩⟩
  · rw [← i]
    exact (c.extrema h (i.trans_lt hm)).2.2.1.mpr s
  · rw [← j]
    exact (d.extrema h (j.trans_lt hm)).2.2.2.mpr ((d.matching_iff h).mp t)

theorem Moore.next_attainment (h : Moore G k) (lo : 3 ≤ m) (hm : m < k) :
    ∃ F, Clean G F ∧ F.card = m ∧ ¬star F ∧ increase G F = low k m + 2*(m-2) := by
  obtain ⟨F,c,i,s,v⟩ := h.broom_witness lo hm
  refine ⟨F,c,i,s,?_⟩
  have u := c.cost h
  rw [i] at u
  have b := low_balance hm
  omega

#print axioms Clean.pair_formula
#print axioms Clean.vertex_bound
#print axioms Clean.next_bound
#print axioms Clean.extrema
#print axioms Moore.attainment
#print axioms Moore.next_attainment
end Shortcuts.Horizon
