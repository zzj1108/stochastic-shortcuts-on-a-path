import Corrected
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d m l : ℝ}
theorem five_exact {f g h u v : ℝ→ℝ} (a : Continuous f) (b : Continuous g)
    (c : Continuous h) (d : Continuous u) (e : Continuous v) :
    unit (fun x=>f x+g x-h x+u x+v x)=unit f+unit g-unit h+unit u+unit v := by
  rw [← integral_join a b c]
  have k:=(a.add b).sub c
  unfold unit
  rw [intervalIntegral.integral_add ((k.add d).intervalIntegrable _ _) (e.intervalIntegrable _ _),
    intervalIntegral.integral_add (k.intervalIntegrable _ _) (d.intervalIntegrable _ _)]

def creditLine (b m l x : ℝ) := slab m l x-ribbon b m x
theorem area_exact (w : Wide a b c d) (j : a+c=2*m) (k : c-a=2*l) :
    area (two (a,c) (b,d))=area base+part a c+part b d+2*(charge m l-(m-b)^3/3) := by
  have hp (x : ℝ) : Continuous (peak b m x):=by unfold peak wedge;fun_prop
  have hc (x : ℝ) : Continuous (credit b m l x):=(lap_cont m l x).sub (hp x)
  have hr : Continuous (ribbon b m):=by unfold ribbon wedge;fun_prop
  have hf : Continuous (creditLine b m l):=(slab_cont m l).sub hr
  have o:=cross_point_eq w j k
  obtain ⟨ha,ab,bc,cd,hd,_,_,g⟩:=w
  have u : 0≤l:=by linarith
  have v : l≤m:=by linarith
  have t : m≤1:=by linarith
  have r : b≤m:=by linarith
  have f (x : ℝ) : unit (credit b m l x)=creditLine b m l x := by
    unfold creditLine
    rw [← cap_area u v t,← peak_row (ha.trans ab) r t]
    exact integral_sub ((lap_cont m l x).intervalIntegrable _ _) ((hp x).intervalIntegrable _ _)
  have z : unit (creditLine b m l)=charge m l-(m-b)^3/3 := by
    rw [← slab_area u v t,← ribbon_area (ha.trans ab) r t]
    exact integral_sub ((slab_cont m l).intervalIntegrable _ _) (hr.intervalIntegrable _ _)
  have q (x : ℝ) : unit (two (a,c) (b,d) x)=unit (onlyEdge (a,c) x)+unit (onlyEdge (b,d) x)-
      unit (base x)+creditLine b m l x+creditLine b m l (1-x) := by
    rw [show two (a,c) (b,d) x=_ from funext (o x),
      five_exact ((edge_reg (a,c)).row x).cont ((edge_reg (b,d)).row x).cont (line_reg.row x).cont
        (hc x) (v:=fun y=>credit b m l (1-x) (1-y)) ((hc (1-x)).comp (continuous_const.sub continuous_id)),
      reflect,f,f]
  unfold area
  simp only [q]
  rw [five_exact (edge_reg (a,c)).rows.cont (edge_reg (b,d)).rows.cont line_reg.rows.cont
    hf (v:=fun x=>creditLine b m l (1-x)) (hf.comp (continuous_const.sub continuous_id)),reflect,z]
  change single (a,c)+single (b,d)-area base+_+_=_
  rw [part_cost ha (ab.trans bc) (cd.trans hd),part_cost (ha.trans ab) (bc.trans cd) hd]
  unfold area;ring

theorem all_exact (w : Wide a b c d) : U (braid a b c d)=area base+lineU a b c d := by
  apply le_antisymm (braid_all w.ha w.ab w.bc w.cd w.hd)
  let v:=triple a b c d
  let s : Labels:=[0,1,2]
  let m:=metric v 0 s
  have t:=good v s (le_refl (0:ℝ))
  have f : m a b≤0:=uses v le_rfl s 0 (by simp [s])
  have g : m a c≤0:=uses v le_rfl s 1 (by simp [s])
  have j : m a d≤0:=uses v le_rfl s 2 (by simp [s])
  have h : ∀ i∈s,m (braid a b c d i).1 (braid a b c d i).2≤0 := by
    intro i hi
    simp [s] at hi
    rcases hi with rfl|rfl|rfl
    · exact g
    · exact j
    · have e:=t.tri b a d
      rw [t.sym b a] at e
      exact e.trans (by change m a b+m a d≤0;linarith)
  have z:=area_le (regular v s le_rfl) (regular (braid a b c d) s le_rfl)
    (c:=0) (fun x y=>by rw [add_zero];exact maximal _ _ t (direct v 0 s) h x y)
  change U (triple a b c d)≤U (braid a b c d)+0 at z
  rw [open_triple w.ha w.ab w.bc w.cd w.hd] at z
  unfold lineU;linarith only [z]
#print axioms area_exact
#print axioms all_exact
end
end LimitPath
