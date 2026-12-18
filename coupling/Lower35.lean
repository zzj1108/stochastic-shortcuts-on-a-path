import Budget35
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
namespace Budget35
open Split33 Spread32

variable {p : Rate} {u : Trio}
def floorCost (s : ℝ) := (1-s)/3 + s*single anchor

theorem anchor_cap : single anchor ≤ 196/1000 := by
  have j : valid (1/5,4/5) := by norm_num [valid]
  apply (anchor_min j).trans
  rw [single_formula j.1 j.2.1 j.2.2,straight_area]
  norm_num [gain]

theorem pair_floor (v : u∈box 3) (i j : Fin 3) :
    2*single anchor-1/3+1/20 ≤ score u [i,j] := by
  have a : low17≤score u [i,j]:=pair17 (valid_of_mem v j) (valid_of_mem v i)
  linarith only [a,low_num17,anchor_cap]

theorem cost_floor (a : Positive p) (b : totalRate p≤1) (v : u∈box 3) :
    floorCost (totalRate p) + pairMass p/20 ≤ cost u p := by
  have f (i : Fin 3) := sub_nonneg.mpr (feasible a b i).2
  have t : 3*single anchor-2/3+3/20 ≤ U u := by linarith only [all_open17 v,anchor_cap]
  have one (i : Fin 3) := anchor_min (valid_of_mem v i)
  have x:=a 0
  have y:=a 1
  have z:=a 2
  have x':=f 0
  have y':=f 1
  have z':=f 2
  simp only [floorCost,totalRate,pairMass,cost,expected,bill,data]
  linarith only [
    mul_le_mul_of_nonneg_left (one 0) (show 0≤p 0*(1-p 1)*(1-p 2) by positivity),
    mul_le_mul_of_nonneg_left (one 1) (show 0≤(1-p 0)*p 1*(1-p 2) by positivity),
    mul_le_mul_of_nonneg_left (one 2) (show 0≤(1-p 0)*(1-p 1)*p 2 by positivity),
    mul_le_mul_of_nonneg_left (pair_floor v 0 1) (show 0≤p 0*p 1*(1-p 2) by positivity),
    mul_le_mul_of_nonneg_left (pair_floor v 0 2) (show 0≤p 0*(1-p 1)*p 2 by positivity),
    mul_le_mul_of_nonneg_left (pair_floor v 1 2) (show 0≤(1-p 0)*p 1*p 2 by positivity),
    mul_le_mul_of_nonneg_left t (show 0≤p 0*p 1*p 2 by positivity)]

theorem lower (a : Positive p) (b : totalRate p≤1) :
    floorCost (totalRate p)+pairMass p/20 ≤ Split33.value p := by
  obtain ⟨u,w⟩:=winner p
  rw [w.value_eq]
  exact cost_floor a b w.1

theorem minimum_iff (a : Positive p) (b : totalRate p≤1) :
    Split33.value p=floorCost (totalRate p) ↔ Concentrated p := by
  constructor
  · intro e
    apply (mass_zero a).mp
    linarith only [e,lower a b,mass_nonneg a]
  · intro h
    have v : (fun _ : Fin 3=>anchor)∈box 3:=mem_of_valid fun _=>anchor_valid
    have m:=(mass_zero a).mpr h
    apply le_antisymm _ (by linarith only [m,lower a b])
    apply (value_le _ v).trans
    rcases h with (⟨c,d⟩|⟨c,d⟩|⟨c,d⟩) <;>
      simp only [floorCost,totalRate,cost,expected,bill,data,c,d] <;> apply le_of_eq <;> ring

theorem at_focus {s : ℝ} (hs : 0≤s) (b : s≤1) :
    Positive (focus s) ∧ totalRate (focus s)=s ∧ Split33.value (focus s)=floorCost s := by
  have a : Positive (focus s) := by intro i;unfold focus;split <;> linarith
  have t : totalRate (focus s)=s:=by
    change s+0+0=s
    ring
  refine ⟨a,t,?_⟩
  exact (minimum_iff a (by rw [t];exact b) |>.mpr (Or.inr (Or.inr ⟨rfl,rfl⟩))).trans (congrArg floorCost t)

#print axioms lower
#print axioms minimum_iff
#print axioms at_focus
end Budget35
end
end LimitPath
