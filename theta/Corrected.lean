import FoldIntegral
import CrossMetric
import OverlapDefect
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c d m l x y : ℝ}

def credit (b m l x y : ℝ) := overlap m l x y-peak b m x y

theorem cross_half (w : Wide a b c d) (g : x≤y) (j : a+c=2*m) (k : c-a=2*l) :
    min (base x y-onlyEdge (a,c) x y) (base x y-onlyEdge (b,d) x y)=credit b m l x y := by
  obtain ⟨_,ab,bc,cd,_,i,o,_⟩:=w
  have u : 0≤l:=by linarith
  have n : m≤1-m:=by linarith
  have h {s t r : ℝ} : min (min r s) (min r t)=min r (min s t) := by
    simp only [min_assoc,min_left_comm,min_comm,min_self]
  rw [straight_saving (ab.trans bc) g j k,
    straight_saving (bc.trans cd) g (m:=1-m) (l:=l) (by linarith) (by linarith),
    ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2),← max_min_distrib_left,h,
    show min (min (m-x) (y-m)) (min (1-m-x) (y-(1-m)))=min (m-x) (m-(1-y)) by
      rw [show m-(1-y)=y-(1-m) by ring]
      apply le_antisymm
      · exact le_min ((min_le_left ..).trans (min_le_left ..)) ((min_le_right ..).trans (min_le_right ..))
      · exact le_min (le_min (min_le_left ..) ((min_le_right ..).trans (by linarith)))
          (le_min ((min_le_left ..).trans (by linarith)) (min_le_right ..)),
    show y-x-l=(m-x)+(m-(1-y))-(m-b) by linarith,
    fold_loss u (by linarith : m-b≤l)]
  unfold credit overlap peak wedge dome clipped cap
  rw [show m-b-(m-x)=x-b by ring,show m-b-(m-(1-y))=1-y-b by ring,mul_sub]

theorem back_zero (w : Wide a b c d) (j : a+c=2*m) (k : c-a=2*l)
    (g : x≤y) : credit b m l y x=0 := by
  obtain ⟨_,ab,bc,_,_,_,o,_⟩:=w
  have n : 0≤l:=by linarith
  have t {p : ℝ} (h : m≤p) : cap m l p=0 ∧ wedge b m p=0 := by
    unfold cap wedge
    rw [max_eq_left (sub_nonpos.mpr h),min_eq_right n,
      max_eq_left ((min_le_right ..).trans (sub_nonpos.mpr h))]
    exact ⟨rfl,rfl⟩
  unfold credit overlap peak
  rcases le_total m y with e|e
  · rw [(t e).1,(t e).2,min_eq_left (cap_nn n ..),min_eq_left (show 0≤wedge b m (1-x) from le_max_left ..)]
    ring
  · have v:=t (show m≤1-x by linarith)
    rw [v.1,v.2,min_eq_right (cap_nn n ..),min_eq_right (show 0≤wedge b m y from le_max_left ..)]
    ring

theorem cross_point_eq (w : Wide a b c d) (j : a+c=2*m) (k : c-a=2*l) (x y : ℝ) :
    two (a,c) (b,d) x y=onlyEdge (a,c) x y+onlyEdge (b,d) x y-base x y+
    credit b m l x y+credit b m l (1-x) (1-y) := by
  have s : credit b m l (1-x) (1-y)=credit b m l y x := by
    unfold credit overlap peak;rw [sub_sub_cancel,min_comm,min_comm (wedge ..)]
  rw [cross_eq_min w,s]
  have f (u v z : ℝ) : min u v=u+v-z+min (z-u) (z-v) := by
    rcases le_total u v with h|h
    · rw [min_eq_left h,min_eq_right (by linarith : z-v≤z-u)];ring
    · rw [min_eq_right h,min_eq_left (by linarith : z-u≤z-v)];ring
  rw [f _ _ (base x y)]
  rcases le_total x y with h|h
  · rw [cross_half w h j k,back_zero w j k h,add_zero]
  · rw [initial.sym x y,(one_pseudo a c).sym x y,(one_pseudo b d).sym x y,
      cross_half w h j k,back_zero w j k h,add_zero]
#print axioms cross_point_eq
end
end LimitPath
