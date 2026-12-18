import Value34
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33

variable {p q : Rate} {X : Site}
theorem low_wall (h : Tube p) (w : Canon p X) (e : p 0=p 2) :
    ¬DifferentiableAt ℝ Split33.value p := by
  have k:= (assignment_gaps h w.1.outer w.2).1
  apply two_contacts w.2 0 (Equiv.swap 0 2) (lt_of_lt_of_le (by norm_num) k)
  intro s
  rw [swap02]
  simp [Split33.line,e]

theorem high_wall (h : Tube p) (w : Canon p X) (e : p 2=p 1) :
    ¬DifferentiableAt ℝ Split33.value p := by
  have k:= (assignment_gaps h w.1.outer w.2).2
  apply two_contacts w.2 2 (Equiv.swap 2 1) (lt_of_lt_of_le (by norm_num) k)
  intro s
  rw [swap21]
  simp [Split33.line,e]

theorem sorted_diff (h : Interior p) (k : Split33.Sorted p) :
    DifferentiableAt ℝ Split33.value p ↔ Split33.Strict p := by
  obtain ⟨X,w,_⟩:=canon_unique h.tube k
  exact ⟨fun d=>⟨lt_of_le_of_ne k.1 (fun e=>low_wall h.tube w e d),
      lt_of_le_of_ne k.2 (fun e=>high_wall h.tube w e d)⟩,
    fun g=>(derivative h g w).differentiableAt⟩

theorem smooth_iff (h : Interior p) :
    DifferentiableAt ℝ Split33.value p ↔ Function.Injective p := by
  obtain ⟨σ,k⟩:=sorted_version h.tube
  have a:=sorted_diff (h.perm σ) k
  constructor
  · intro d
    have v : DifferentiableAt ℝ Split33.value (p ∘ σ) := diff_perm _ σ.symm (by rw [Split33.back];exact d)
    have u:=(strict_inj (a.mp v)).comp σ.symm.injective
    rwa [Split33.back] at u
  · intro j
    have u:=j.comp σ.injective
    exact diff_perm p σ (a.mpr ⟨lt_of_le_of_ne k.1 (u.ne (by decide)),
      lt_of_le_of_ne k.2 (u.ne (by decide))⟩)

variable {u : Trio}
theorem cusp {c : ℝ} {u : Trio} (w : Win u p) (i : Fin 3) (σ : Label18)
    (hc : 8/100000≤c) (e : ∀ s, cost u (Split33.line p i s)-cost u ((Split33.line p i s) ∘ σ)=s*c)
    {t : ℝ} (ht : 0≤t) :
    Split33.value (Split33.line p i t)+Split33.value (Split33.line p i (-t))+8*t/100000 ≤ 2*Split33.value p := by
  have a:=value_le (Split33.line p i t ∘ σ) w.1
  rw [value_perm] at a
  have b:=value_le (Split33.line p i (-t)) w.1
  rw [w.value_eq]
  linarith only [a,b,e t,symmetric_sum u p i t,mul_le_mul_of_nonneg_left hc ht]

theorem corners (h : Tube p) (k : Split33.Sorted p) :
    (p 0=p 2 → ∀ t : ℝ, 0≤t → Split33.value (Split33.line p 0 t)+Split33.value (Split33.line p 0 (-t))+8*t/100000 ≤ 2*Split33.value p) ∧
    (p 2=p 1 → ∀ t : ℝ, 0≤t → Split33.value (Split33.line p 2 t)+Split33.value (Split33.line p 2 (-t))+8*t/100000 ≤ 2*Split33.value p) := by
  obtain ⟨X,w,_⟩:=canon_unique h k
  obtain ⟨f,g⟩:=assignment_gaps h w.1.outer w.2
  constructor
  · intro e t ht
    refine cusp w.2 0 (Equiv.swap 0 2) f ?_ ht
    intro s;rw [swap02];simp [Split33.line,e]
  · intro e t ht
    refine cusp w.2 2 (Equiv.swap 2 1) (le_trans (by norm_num : (8:ℝ)/100000≤3/1000) g) ?_ ht
    intro s;rw [swap21];simp [Split33.line,e]

theorem phase_diagram (p : Rate) (h : Interior p) :
    (DifferentiableAt ℝ Split33.value p ↔ Function.Injective p) ∧
    ∃ σ : Label18, Split33.Sorted (p ∘ σ) ∧ Nat.card (Split33.All p)=Split33.copies (p ∘ σ) ∧
      ∃! X : Site, Canon (p ∘ σ) X :=
  ⟨smooth_iff h,classification h.tube⟩


#print axioms smooth_iff
#print axioms corners
#print axioms phase_diagram

end Tube34
end
end LimitPath
