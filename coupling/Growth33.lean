import Cubic33
import Assignment33
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Split33
open Spread32

variable {X Y : Site} {p q : Rate} {d s : ℝ}
theorem at_quarter (a : Region X) (b : Region Y) : sq X Y / 48 ≤ bend X Y Q := by
  have h:=middle16 a b
  simp only [bend,eqQ,wire,sq,midpoint]
  rw [quarter16 (order16 a),quarter16 (order16 b),quarter16 (order16 (mid16 a b))]
  linarith only [h]

theorem extend (a : Tight X) (b : Tight Y) (k : Within X Y d) (m : |s| * d=1/1000) :
    Region (step (midpoint X Y) (delta X Y) s) := by
  apply center_region
  intro i
  have z : |s * delta X Y i| ≤ 1/2000 := by
    rw [abs_mul,delta,abs_div,abs_of_pos (show (0:ℝ)<2 by norm_num),abs_sub_comm]
    linarith only [mul_le_mul_of_nonneg_left (k i) (abs_nonneg s),m]
  have e:=(a.mid b) i
  simp only [step,abs_le] at z e ⊢
  constructor <;> linarith only [z,e]

theorem scaled (hp : Local p) (a : Tight X) (b : Tight Y) (k : Within X Y d)
    (m : |s| * d=1/1000) : s^2*bend X Y Q - s^2*bend X Y p ≤ 12*eps := by
  have u:=extend a b k m
  have v:=extend a b k (s:= -s) (by rw [abs_neg];exact m)
  have f:=(abs_le.mp (compareQ hp (wire (step (midpoint X Y) (delta X Y) s))
    (wire (midpoint X Y)))).1
  have g:=(abs_le.mp (compareQ hp (wire (step (midpoint X Y) (delta X Y) (-s)))
    (wire (midpoint X Y)))).1
  rw [amplify Q a b s u v,amplify p a b s u v]
  simp only [eqQ]
  linarith only [f,g]

theorem growth (hp : Local p) (a : Tight X) (b : Tight Y) (k : Within X Y d)
    (hd : 0<d) (n : d^2 ≤ sq X Y) : d^2/50 ≤ bend X Y p := by
  let t:=1/(1000*d)
  have m : |t| * d=1/1000 := by
    unfold t
    rw [abs_of_pos (by positivity : 0<1/(1000*d))]
    field_simp
    ring
  have g:=scaled hp a b k m
  have e : (1000*d)^2*t^2=1:=by unfold t;field_simp
  have f:=mul_le_mul_of_nonneg_left g (sq_nonneg (1000*d))
  rw [mul_sub,←mul_assoc,←mul_assoc _ (t^2) (bend X Y p),e,one_mul,one_mul] at f
  unfold eps at f
  linarith only [n,f,at_quarter a.region b.region,sq_nonneg d]

theorem lipschitz (hp : Local p) (hq : Local q) (a : Tight X) (b : Tight Y)
    (i : Win (wire X) p) (j : Win (wire Y) q) (l : Apart p q s) :
    Within X Y (1800*s) := by
  obtain ⟨d,h,k,n⟩:=largest X Y
  have f : 0≤s := (abs_nonneg _).trans (l 0)
  suffices e : d≤1800*s from fun t=>(k t).trans e
  by_contra! z
  have m : 0<d:=by linarith only [z,f]
  have r:=growth hp a b k m n
  unfold bend at r
  have u:=i.2 _ (a.mid b).region.mem
  have v:=j.2 _ a.region.mem
  have t:=(abs_le.mp (rate_bound hp hq l (data_close k.sym.wires))).2
  linarith only [t,u,v,r,mul_lt_mul_of_pos_right z m]

theorem unique (hp : Local p) (a : Tight X) (b : Tight Y)
    (i : Win (wire X) p) (j : Win (wire Y) p) : X=Y := by
  have h:=lipschitz hp hp a b i j (s:=0) (by intro u;simp)
  funext n
  have f:=h n
  simpa [sub_eq_zero] using f

#print axioms growth
#print axioms lipschitz
#print axioms unique
end Split33
end
end LimitPath
