import Value33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {p : Rate} {X : Site} {c : ℝ} {u : Trio}
def line (p : Rate) (i : Fin 3) (s : ℝ) : Rate := fun j=>p j + if i=j then s else 0

theorem line_zero (p : Rate) (i : Fin 3) : line p i 0 = p := by funext j;simp [line]
theorem line_diff (p : Rate) (i : Fin 3) : DifferentiableAt ℝ (line p i) 0 := by
  apply differentiableAt_pi.mpr
  intro j
  by_cases h : i=j <;> simp [line,h]
  fun_prop

theorem two_contacts (w : Win u p) (i : Fin 3) (σ : Label18) (hc : 0<c)
    (e : ∀ s, cost u (line p i s)-cost u ((line p i s) ∘ σ)=s*c) :
    ¬DifferentiableAt ℝ value p := by
  intro j
  let f := fun s : ℝ => cost u (line p i s)-value (line p i s)
  have h : DifferentiableAt ℝ f 0 :=
    ((smooth u _).comp 0 (line_diff p i)).sub ((by rwa [line_zero] :
      DifferentiableAt ℝ value (line p i 0)).comp 0 (line_diff p i))
  have r : f 0=0 := by unfold f;rw [line_zero,w.value_eq,sub_self]
  have a : IsLocalMin f 0 := by
    filter_upwards with s
    change f 0 ≤ f s
    rw [r]
    exact sub_nonneg.mpr (value_le _ w.1)
  have b : IsLocalMin (fun s=>f s-s*c) 0 := by
    filter_upwards with s
    change f 0-0*c ≤ f s-s*c
    have t:=value_le (line p i s ∘ σ) w.1
    rw [value_perm] at t
    rw [r]
    unfold f
    linarith only [t,e s]
  have k:=a.hasDerivAt_eq_zero h.hasDerivAt
  have l:=b.hasDerivAt_eq_zero (h.hasDerivAt.sub ((hasDerivAt_id' (0:ℝ)).mul_const c))
  linarith only [hc,k,l]

theorem low_wall (h : Local p) (w : Canon p X) (e : p 0=p 2) :
    ¬DifferentiableAt ℝ value p := by
  have k:= (assignment_gaps w.1 h).1
  apply two_contacts w.2 0 (Equiv.swap 0 2) (lt_of_lt_of_le (by norm_num) k)
  intro s
  rw [swap02]
  simp [line,e]

theorem high_wall (h : Local p) (w : Canon p X) (e : p 2=p 1) :
    ¬DifferentiableAt ℝ value p := by
  have k:= (assignment_gaps w.1 h).2
  apply two_contacts w.2 2 (Equiv.swap 2 1) (lt_of_lt_of_le (by norm_num) k)
  intro s
  rw [swap21]
  simp [line,e]

theorem sorted_diff (h : Inside p) (k : Sorted p) :
    DifferentiableAt ℝ value p ↔ Strict p := by
  obtain ⟨X,w,_⟩:=canon_unique h.local' k
  exact ⟨fun d=>⟨lt_of_le_of_ne k.1 (fun e=>low_wall h.local' w e d),
      lt_of_le_of_ne k.2 (fun e=>high_wall h.local' w e d)⟩,
    fun g=>(derivative h g w).differentiableAt⟩

theorem strict_inj (h : Strict p) : Function.Injective p := by
  intro i j k
  rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
    rcases cover3 0 1 2 j (by unfold Order3;decide) with rfl|rfl|rfl <;>
    first | rfl | linarith only [h.1,h.2,k]

theorem smooth_iff (h : Inside p) :
    DifferentiableAt ℝ value p ↔ Function.Injective p := by
  obtain ⟨σ,k⟩:=sorted_version h.local'
  have a:=sorted_diff (h.perm σ) k
  constructor
  · intro d
    have v : DifferentiableAt ℝ value (p ∘ σ) := diff_perm _ σ.symm (by rw [back];exact d)
    have u:=(strict_inj (a.mp v)).comp σ.symm.injective
    rwa [back] at u
  · intro j
    have u:=j.comp σ.injective
    exact diff_perm p σ (a.mpr ⟨lt_of_le_of_ne k.1 (u.ne (by decide)),
      lt_of_le_of_ne k.2 (u.ne (by decide))⟩)

#print axioms two_contacts
#print axioms smooth_iff
end Split33
end
end LimitPath
