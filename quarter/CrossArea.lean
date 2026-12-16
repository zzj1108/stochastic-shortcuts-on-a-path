import Crossing
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open intervalIntegral
theorem unit_five {d f g h u v : ℝ→ℝ} (a : Continuous d) (b : Continuous f) (c : Continuous g)
    (e : Continuous h) (i : Continuous u) (j : Continuous v)
    (w : ∀ t,d t≤f t+g t-h t+u t+v t) :
    unit d≤unit f+unit g-unit h+unit u+unit v := by
  rw [← integral_join b c e]
  have k:= (b.add c).sub e
  unfold unit
  rw [← integral_add (k.intervalIntegrable _ _) (i.intervalIntegrable _ _),
    ← integral_add ((k.add i).intervalIntegrable _ _) (j.intervalIntegrable _ _)]
  exact integral_mono_on (by norm_num) (a.intervalIntegrable _ _)
    (((k.add i).add j).intervalIntegrable _ _) (fun t _=> w t)

theorem cross_area {a b c d l : ℝ} (ha : 0≤a) (hd : d≤1) (hl : 0≤l)
    (i : b=a+l) (j : c=b+l) (k : d=c+l) (r : b+c=1) :
    area (two (a,c) (b,d))≤area base+part a c+part b d+2*charge b l := by
  have w : l≤b:=by linarith
  have z : b≤1:=by linarith
  have h (x : ℝ) : unit (two (a,c) (b,d) x)≤unit (onlyEdge (a,c) x)+unit (onlyEdge (b,d) x)-
      unit (base x)+slab b l x+slab b l (1-x) := by
    have t:=unit_five (((two_reg (a,c) (b,d)).row x).cont)
      ((edge_reg (a,c)).row x).cont ((edge_reg (b,d)).row x).cont (line_reg.row x).cont
      (lap_cont b l x) (v:=fun y=>overlap b l (1-x) (1-y))
      ((lap_cont b l (1-x)).comp (continuous_const.sub continuous_id)) (cross_point hl i j k r x)
    rw [reflect,cap_area hl w z,cap_area hl w z] at t
    exact t
  have t:=unit_five (two_reg (a,c) (b,d)).rows.cont (edge_reg (a,c)).rows.cont
    (edge_reg (b,d)).rows.cont line_reg.rows.cont (slab_cont b l) (v:=fun x=>slab b l (1-x))
    ((slab_cont b l).comp (continuous_const.sub continuous_id)) h
  rw [reflect,slab_area hl w z] at t
  change area _≤single (a,c)+single (b,d)-area base+charge b l+charge b l at t
  rw [part_cost ha (by linarith : a≤c) (by linarith),
    part_cost (by linarith : 0≤b) (by linarith : b≤d) hd] at t
  linarith only [t]
#print axioms cross_area
end
end LimitPath
