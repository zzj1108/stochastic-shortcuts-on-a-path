import Global15
import Finite15
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p : ℝ}

theorem interval_outside15 (t : SwitchAt p) :
    ∃ r : ℝ, 1/20000000≤r ∧ r<edge15 ∧ edge15<p ∧ HubAt r ∧
    (∀ q : ℝ, r<q → q<1 → ¬HubAt q) ∧
    (∀ v∈hubSet ∪ wideSet,energy mid15.plan p+11/1000000<energy v p) := by
  obtain ⟨r,h,k,g,z⟩:=new_last_hub
  exact ⟨r,h,k,by linarith [t.1,threshold_order15],g,z,at_old_switch t⟩

#print axioms Net.theta
#print axioms skew_bound
#print axioms skew_delta
#print axioms escape
#print axioms no_wide
#print axioms no_label_escape
#print axioms after15
#print axioms interval_outside15
#print axioms quarter_vertex_hub15
#print axioms quarter_vertex_wide15
#print axioms finite_window_exact
end
end LimitPath
