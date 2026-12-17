import Window30
import Inverse30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p t : ℝ} {u : Trio}

/-- One distinguished ordered branch. The ambient metric on Output4 is the sup norm. -/
theorem continuation30 (hp : Range30 p) :
    (∀ v∈hubSet,energy (layout30 p) p≤energy v p) ∧
    (∀ v∈hubSet,(∀ w∈hubSet,energy v p≤energy w p) ↔ aligned30 p v) ∧
    (∀ n,‖walk30 n p-site30 p‖≤1/10*(3/4)^n) ∧
    (∀ q, Range30 q → 1/20*|p-q|≤dist30 (site30 p) (site30 q) ∧
        dist30 (site30 p) (site30 q)≤12/5*|p-q|) :=
  ⟨fun _ o=>hub_min30 hp o,fun _ k=>best_hub30 hp k,
    fun n=>(dist_base30 _ _).trans (walk_bound30 hp n),fun _ v=>bilipschitz30 hp v⟩

theorem switch_corner30 (h : SwitchAt t) :
    wins30 (layout30 t) t ∧
    (∃! b : ℝ × ℝ, OptimalB t b.1 b.2) ∧
    (∀ c d, OptimalB t c d → wins30 (strip c d) t ∧ ¬HasHub (strip c d)) ∧
    ¬DifferentiableAt ℝ restricted30 t ∧ dist30 witness30 (site30 t)≤1/10^12 := by
  have hp:=window_range30 (window_switch30 h)
  have k : t≤1/2:=by linarith [hp.2]
  refine ⟨hub_tie30 h,unique_braid hp.1 k,?_,corner30 h,enclose30 (window_switch30 h)⟩
  intro c d o
  obtain ⟨_,j,l⟩:=strict_braid hp.1 k o
  exact ⟨braid_tie30 h o,separate j l⟩

#print axioms continuation30
#print axioms switch_corner30
#print axioms alternative30
#print axioms global_branch30
end
end LimitPath
