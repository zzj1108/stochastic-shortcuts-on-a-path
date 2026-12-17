import Classify30
import BraidMain
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {p a x y z c d i j k : ℝ}

def Window30 (p : ℝ) := lowCut≤p ∧ p≤highCut
theorem window_range30 (h : Window30 p) : Range30 p := by
  obtain ⟨l,r⟩:=h
  unfold lowCut at l
  unfold highCut at r
  exact ⟨by linarith,by linarith⟩

theorem window_switch30 (t : SwitchAt p) : Window30 p := ⟨t.1.le,t.2.1.le⟩

theorem left_speed30 (h : Window30 p) (g : i+p*j+p*p*k ≤ fence p)
    (r : fence rightMark+1/5000000 < i+rightMark*j+rightMark*rightMark*k)
    (u : k≤1) : 1067/4000<j+2*p*k := by
  obtain ⟨l,b⟩:=h
  have v : 0<rightMark-p := by linarith [cut_order]
  have w : rightMark-p≤105/1000000 := by
    unfold lowCut at l; unfold rightMark;linarith
  have s:=pow_le_pow_left₀ v.le w 2
  have t:=mul_le_of_le_one_right (sq_nonneg (rightMark-p)) u
  by_contra! m
  have d:=mul_le_mul_of_nonneg_left m v.le
  unfold fence at g r
  linarith only [g,r,s,t,d,w]

theorem right_speed30 (h : Window30 p) (g : i+p*j+p*p*k ≤ fence p)
    (r : fence leftMark+1/5000000 < i+leftMark*j+leftMark*leftMark*k)
    (u : k≤1) : j+2*p*k<1053/4000 := by
  obtain ⟨l,b⟩:=h
  have v : 0<p-leftMark := by linarith [cut_order]
  have w : p-leftMark≤105/1000000 := by
    unfold highCut at b; unfold leftMark;linarith
  have s:=pow_le_pow_left₀ v.le w 2
  have t:=mul_le_of_le_one_right (sq_nonneg (p-leftMark)) u
  by_contra! m
  have d:=mul_le_mul_of_nonneg_left m v.le
  unfold fence at g r
  linarith only [g,r,s,t,d,w]

def speedH30 (p a x y z : ℝ) := hj a x y z+2*p*hk a x y z
def speedB30 (p c d : ℝ) := bj c d+2*p*bk c d

theorem hspeed30 (h : Window30 p) (o : Ordered4 a x y z)
    (m : ∀ v∈hubSet,energy (triple a x y z) p≤energy v p) :
    1067/4000<speedH30 p a x y z := by
  have t0 : Ordered4 (20097487143/100000000000) (68466824089/100000000000)
      (78652335620/100000000000) (85856097976/100000000000) := by norm_num [Ordered4]
  have s:=m _ (outer_hub t0)
  rw [outer_cost o,outer_cost t0] at s
  have e : starC false p p a x y z≤fence p :=
    (le_of_mul_le_mul_left (le_of_add_le_add_left s) (window_range30 h).1).trans (ref_upper h.1 h.2).1
  have r:=lowerMarkHub o
  rw [hform a x y z p p,show (p+p)/2=p by ring] at e
  rw [hform a x y z rightMark rightMark,show (rightMark+rightMark)/2=rightMark by ring] at r
  exact left_speed30 h e r (cap_h o)

theorem bspeed30 (h : Window30 p) (o : OptimalB p c d) :
    speedB30 p c d<1053/4000 := by
  have g0 : admissible (17307301117/100000000000) (29280389301/100000000000) :=
    by norm_num [admissible]
  have e : braidC p p c d≤fence p := (o.2 _ _ g0).trans (ref_upper h.1 h.2).2
  have r:=lowerMarkBraid o.1
  rw [bform c d p p,show (p+p)/2=p by ring] at e
  rw [bform c d leftMark leftMark,show (leftMark+leftMark)/2=leftMark by ring] at r
  exact right_speed30 h e r (cap_b o.1)

theorem cubic_deriv30 {f : ℝ→ℝ} (p : ℝ) (h : ∀ r, f r=area base+r*(i+r*j+r*r*k)) :
    HasDerivAt f (i+p*j+p*p*k+p*(j+2*p*k)) p := by
  rw [funext h]
  have t:=hasDerivAt_id' p
  have s:=((t.mul_const j).const_add i).add ((t.mul t).mul_const k)
  convert (t.mul s).const_add (area base) using 1
  ring

#print axioms hspeed30
#print axioms bspeed30
end
end LimitPath
