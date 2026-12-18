import Lower35
import Upper35
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace LimitPath
noncomputable section
namespace Budget35
open Split33

variable {p : Rate}
theorem all_equal (e : Balanced p) : uniform (totalRate p) = p := by
  funext i
  rcases cover3 0 1 2 i (by unfold Order3;decide) with rfl|rfl|rfl <;>
    unfold uniform totalRate <;> linarith only [e.1,e.2]

theorem upper_closed (h : Positive p) (b : totalRate p≤1) :
    Split33.value p+spread p/300 ≤ Split33.value (uniform (totalRate p)) := by
  by_cases s : 0<totalRate p
  · exact upper h b s
  have e : Balanced p := by
    unfold totalRate at s
    constructor <;> linarith only [s,h 0,h 1,h 2]
  rw [all_equal e,(spread_zero p).mpr e]
  simp

theorem maximum_iff (h : Positive p) (b : totalRate p≤1) :
    Split33.value p=Split33.value (uniform (totalRate p)) ↔ Balanced p := by
  constructor
  · intro f
    apply (spread_zero p).mp
    linarith only [f,upper_closed h b,spread_nonneg p]
  · intro e;rw [all_equal e]

theorem at_uniform {s : ℝ} (hs : 0≤s) :
    Positive (uniform s) ∧ totalRate (uniform s)=s := by
  refine ⟨fun i=>?_,?_⟩
  · unfold uniform;positivity
  · unfold totalRate uniform;ring

theorem fixed_budget {s : ℝ} (a : 0≤s) (b : s≤1) :
    Positive (focus s) ∧ totalRate (focus s)=s ∧ Split33.value (focus s)=floorCost s ∧
    Positive (uniform s) ∧ totalRate (uniform s)=s ∧
    ∀ p : Rate, Positive p → totalRate p=s →
      (Split33.value (focus s)+pairMass p/20 ≤ Split33.value p) ∧
      (Split33.value p+spread p/300 ≤ Split33.value (uniform s)) ∧
      (Split33.value p=Split33.value (focus s) ↔ Concentrated p) ∧
      (Split33.value p=Split33.value (uniform s) ↔ Balanced p) := by
  obtain ⟨f,g,e⟩:=at_focus a b
  obtain ⟨t,u⟩:=at_uniform a
  refine ⟨f,g,e,t,u,?_⟩
  intro p h j
  subst s
  rw [e]
  exact ⟨lower h b,upper_closed h b,minimum_iff h b,maximum_iff h b⟩

theorem anchor_exact : single anchor=(2-Real.sqrt 2)/3 := by
  have a:=anchor_valid
  rw [show anchor=(anchor.1,anchor.2) from rfl,single_formula a.1 a.2.1 a.2.2,straight_area]
  simp only [anchor,center,τ,gain]
  have h:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  linarith only [h,congrArg (fun x : ℝ=>x*Real.sqrt 2) h]

theorem exact_minimum {s : ℝ} (a : 0≤s) (b : s≤1) :
    Split33.value (focus s)=(1-(Real.sqrt 2-1)*s)/3 := by
  rw [(at_focus a b).2.2,floorCost,anchor_exact]
  ring

theorem range_gap {s : ℝ} (a : 0≤s) (b : s≤1) :
    Split33.value (focus s)+s^2/60≤Split33.value (uniform s) := by
  obtain ⟨h,e⟩:=at_uniform a
  have f:=lower h (e.trans_le b)
  rw [e,←(at_focus a b).2.2] at f
  have j : pairMass (uniform s)=s^2/3:=by unfold pairMass uniform;ring
  rw [j] at f
  linarith only [f]

#print axioms exact_minimum
#print axioms range_gap
#print axioms upper_closed
#print axioms maximum_iff
#print axioms fixed_budget
end Budget35
end
end LimitPath
