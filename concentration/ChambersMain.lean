import Wall33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {p : Rate} {X : Site}
theorem symmetric_sum (u : Trio) (p : Rate) (i : Fin 3) (t : ℝ) :
    cost u (line p i t)+cost u (line p i (-t)) = 2*cost u p := by
  rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
    simp [cost,expected,bill,line] <;> ring

theorem cusp {c : ℝ} {u : Trio} (w : Win u p) (i : Fin 3) (σ : Label18)
    (hc : 1/4000≤c) (e : ∀ s, cost u (line p i s)-cost u ((line p i s) ∘ σ)=s*c)
    {t : ℝ} (ht : 0≤t) :
    value (line p i t)+value (line p i (-t))+t/4000 ≤ 2*value p := by
  have a:=value_le (line p i t ∘ σ) w.1
  rw [value_perm] at a
  have b:=value_le (line p i (-t)) w.1
  rw [w.value_eq]
  linarith only [a,b,e t,symmetric_sum u p i t,mul_le_mul_of_nonneg_left hc ht]

theorem corners (h : Local p) (k : Sorted p) :
    (p 0=p 2 → ∀ t : ℝ, 0≤t → value (line p 0 t)+value (line p 0 (-t))+t/4000 ≤ 2*value p) ∧
    (p 2=p 1 → ∀ t : ℝ, 0≤t → value (line p 2 t)+value (line p 2 (-t))+t/4000 ≤ 2*value p) := by
  obtain ⟨X,w,_⟩:=canon_unique h k
  obtain ⟨f,g⟩:=assignment_gaps w.1 h
  constructor
  · intro e t ht
    refine cusp w.2 0 (Equiv.swap 0 2) f ?_ ht
    intro s;rw [swap02];simp [line,e]
  · intro e t ht
    refine cusp w.2 2 (Equiv.swap 2 1) g ?_ ht
    intro s;rw [swap21];simp [line,e]

theorem chambers (h : Local p) (k : Sorted p) :
    (∃! X, Canon p X) ∧ Nat.card (All p)=copies p ∧
    ∀ X, Canon p X →
      (0<X 0 ∧ X 0<X 1 ∧ X 1<X 2 ∧ X 2<X 3 ∧ X 3<1 ∧ X 1-X 0<X 3-X 2) ∧
      ∀ u, Win u p ↔ ∃ b : Bool, ∃ σ : Label18, p ∘ σ=p ∧ rep18 (wire X) (b,σ)=u := by
  obtain ⟨X,r,_⟩:=canon_unique h k
  exact ⟨canon_unique h k,card h k r,fun _ a=>⟨ordered16 a.1.region,classify h k a⟩⟩

theorem phase_diagram (p : Rate) (h : ∀ i, |p i - 1/4|<1/10^11) :
    (DifferentiableAt ℝ value p ↔ Function.Injective p) ∧
    ∃ σ : Label18, Sorted (p ∘ σ) ∧ Nat.card (All p)=copies (p ∘ σ) ∧
      ∃! X : Site, Canon (p ∘ σ) X :=
  ⟨smooth_iff h,classification (Inside.local' h)⟩

#print axioms chambers
#print axioms corners
#print axioms lipschitz
#print axioms derivative
#print axioms phase_diagram
end Split33
end
end LimitPath
