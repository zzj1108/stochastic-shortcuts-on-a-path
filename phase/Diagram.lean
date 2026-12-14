import Roots
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 8000
namespace Packed
open Finset

noncomputable section

def diagram (v : P) (x : ℝ) : Prop :=
  (v = V0 ∧ x ≤ r0) ∨
  (v = V1 ∧ r0 ≤ x ∧ x ≤ r1) ∨
  (v = V2 ∧ r1 ≤ x ∧ x ≤ r2) ∨
  (v = V3 ∧ r2 ≤ x ∧ x ≤ r3) ∨
  (v = V4 ∧ r3 ≤ x ∧ x ≤ r4) ∨
  (v = V5 ∧ r4 ≤ x ∧ (x ≤ 2 ∨ 6 ≤ x)) ∨
  (v = V6 ∧ 2 ≤ x ∧ x ≤ 6)

theorem phase_odds (v : P) {x : ℝ} (hx : 0<x) : top 18 v x ↔ diagram v x := by
  rw [hull18.iff_top hx]
  change (v ∈ [V0,V1,V2,V3,V4,V5,V6] ∧
    ∀ w ∈ [V0,V1,V2,V3,V4,V5,V6], val w x ≤ val v x) ↔ _
  simp only [List.mem_cons,List.not_mem_nil,or_false]
  obtain ⟨_,s1,s2,s3,s4,s5⟩ := thresholds
  have c0 := compare0 hx
  have c1 := compare1 hx
  have c2 := compare2 hx
  have c3 := compare3 hx
  have c4 := compare4 hx
  have c5 := compare5 x
  unfold diagram
  constructor
  · rintro ⟨mem,h⟩
    have v0 := h V0 (by simp)
    have v1 := h V1 (by simp)
    have v2 := h V2 (by simp)
    have v3 := h V3 (by simp)
    have v4 := h V4 (by simp)
    have v5 := h V5 (by simp)
    have v6 := h V6 (by simp)
    rcases mem with rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact (Or.inl ⟨rfl,c0.1.mp v1⟩)
    · exact (Or.inr (Or.inl ⟨rfl,c0.2.mp v0,c1.1.mp v2⟩))
    · exact (Or.inr (Or.inr (Or.inl ⟨rfl,c1.2.mp v1,c2.1.mp v3⟩)))
    · exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c2.2.mp v2,c3.1.mp v4⟩))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c3.2.mp v3,c4.1.mp v5⟩)))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl,c4.2.mp v4,c5.1.mp v6⟩))))))
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl,c5.2.mp v5⟩))))))
  · rintro (⟨rfl,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩ | ⟨rfl,l,u⟩)
    · refine ⟨by simp,?_⟩
      have b0 : x ≤ r0 := u
      have k0 := c0.1.mpr b0
      have b1 : x ≤ r1 := b0.trans s1.le
      have k1 := c1.1.mpr b1
      have b2 : x ≤ r2 := b1.trans s2.le
      have k2 := c2.1.mpr b2
      have b3 : x ≤ r3 := b2.trans s3.le
      have k3 := c3.1.mpr b3
      have b4 : x ≤ r4 := b3.trans s4.le
      have k4 := c4.1.mpr b4
      have k5 := c5.1.mpr (Or.inl (b4.trans s5.le))
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact le_rfl
      · exact k0
      · exact k1.trans (k0)
      · exact k2.trans (k1.trans (k0))
      · exact k3.trans (k2.trans (k1.trans (k0)))
      · exact k4.trans (k3.trans (k2.trans (k1.trans (k0))))
      · exact k5.trans (k4.trans (k3.trans (k2.trans (k1.trans (k0)))))
    · refine ⟨by simp,?_⟩
      have b0 : r0 ≤ x := l
      have k0 := c0.2.mpr b0
      have b1 : x ≤ r1 := u
      have k1 := c1.1.mpr b1
      have b2 : x ≤ r2 := b1.trans s2.le
      have k2 := c2.1.mpr b2
      have b3 : x ≤ r3 := b2.trans s3.le
      have k3 := c3.1.mpr b3
      have b4 : x ≤ r4 := b3.trans s4.le
      have k4 := c4.1.mpr b4
      have k5 := c5.1.mpr (Or.inl (b4.trans s5.le))
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0
      · exact le_rfl
      · exact k1
      · exact k2.trans (k1)
      · exact k3.trans (k2.trans (k1))
      · exact k4.trans (k3.trans (k2.trans (k1)))
      · exact k5.trans (k4.trans (k3.trans (k2.trans (k1))))
    · refine ⟨by simp,?_⟩
      have b1 : r1 ≤ x := l
      have k1 := c1.2.mpr b1
      have b0 : r0 ≤ x := s1.le.trans b1
      have k0 := c0.2.mpr b0
      have b2 : x ≤ r2 := u
      have k2 := c2.1.mpr b2
      have b3 : x ≤ r3 := b2.trans s3.le
      have k3 := c3.1.mpr b3
      have b4 : x ≤ r4 := b3.trans s4.le
      have k4 := c4.1.mpr b4
      have k5 := c5.1.mpr (Or.inl (b4.trans s5.le))
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0.trans (k1)
      · exact k1
      · exact le_rfl
      · exact k2
      · exact k3.trans (k2)
      · exact k4.trans (k3.trans (k2))
      · exact k5.trans (k4.trans (k3.trans (k2)))
    · refine ⟨by simp,?_⟩
      have b2 : r2 ≤ x := l
      have k2 := c2.2.mpr b2
      have b1 : r1 ≤ x := s2.le.trans b2
      have k1 := c1.2.mpr b1
      have b0 : r0 ≤ x := s1.le.trans b1
      have k0 := c0.2.mpr b0
      have b3 : x ≤ r3 := u
      have k3 := c3.1.mpr b3
      have b4 : x ≤ r4 := b3.trans s4.le
      have k4 := c4.1.mpr b4
      have k5 := c5.1.mpr (Or.inl (b4.trans s5.le))
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0.trans (k1.trans (k2))
      · exact k1.trans (k2)
      · exact k2
      · exact le_rfl
      · exact k3
      · exact k4.trans (k3)
      · exact k5.trans (k4.trans (k3))
    · refine ⟨by simp,?_⟩
      have b3 : r3 ≤ x := l
      have k3 := c3.2.mpr b3
      have b2 : r2 ≤ x := s3.le.trans b3
      have k2 := c2.2.mpr b2
      have b1 : r1 ≤ x := s2.le.trans b2
      have k1 := c1.2.mpr b1
      have b0 : r0 ≤ x := s1.le.trans b1
      have k0 := c0.2.mpr b0
      have b4 : x ≤ r4 := u
      have k4 := c4.1.mpr b4
      have k5 := c5.1.mpr (Or.inl (b4.trans s5.le))
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0.trans (k1.trans (k2.trans (k3)))
      · exact k1.trans (k2.trans (k3))
      · exact k2.trans (k3)
      · exact k3
      · exact le_rfl
      · exact k4
      · exact k5.trans (k4)
    · refine ⟨by simp,?_⟩
      have b4 : r4 ≤ x := l
      have k4 := c4.2.mpr b4
      have b3 : r3 ≤ x := s4.le.trans b4
      have k3 := c3.2.mpr b3
      have b2 : r2 ≤ x := s3.le.trans b3
      have k2 := c2.2.mpr b2
      have b1 : r1 ≤ x := s2.le.trans b2
      have k1 := c1.2.mpr b1
      have b0 : r0 ≤ x := s1.le.trans b1
      have k0 := c0.2.mpr b0
      have k5 := c5.1.mpr u
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0.trans (k1.trans (k2.trans (k3.trans (k4))))
      · exact k1.trans (k2.trans (k3.trans (k4)))
      · exact k2.trans (k3.trans (k4))
      · exact k3.trans (k4)
      · exact k4
      · exact le_rfl
      · exact k5
    · refine ⟨by simp,?_⟩
      have k5 := c5.2.mpr ⟨l,u⟩
      have b4 : r4 ≤ x := s5.le.trans l
      have k4 := c4.2.mpr b4
      have b3 : r3 ≤ x := s4.le.trans b4
      have k3 := c3.2.mpr b3
      have b2 : r2 ≤ x := s3.le.trans b3
      have k2 := c2.2.mpr b2
      have b1 : r1 ≤ x := s2.le.trans b2
      have k1 := c1.2.mpr b1
      have b0 : r0 ≤ x := s1.le.trans b1
      have k0 := c0.2.mpr b0
      rintro w (rfl|rfl|rfl|rfl|rfl|rfl|rfl)
      · exact k0.trans (k1.trans (k2.trans (k3.trans (k4.trans (k5)))))
      · exact k1.trans (k2.trans (k3.trans (k4.trans (k5))))
      · exact k2.trans (k3.trans (k4.trans (k5)))
      · exact k3.trans (k4.trans (k5))
      · exact k4.trans (k5)
      · exact k5
      · exact le_rfl

theorem phase_diagram (v : P) {p : ℝ} (hp : 0<p) (h : p<1) :
    optimal 18 v p ↔ diagram v (odds p) :=
  (optimal_iff hp h _ _).trans (phase_odds v (positive_odds hp h))

#print axioms phase_diagram
end
end Packed
