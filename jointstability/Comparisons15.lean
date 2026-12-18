import StartHub
import BridgeHub
import TurnHub
import LeftHub
import InsideHub
import RightHub
import LeftWide
import InsideWide
import RightWide
import NewQuarterHub
import NewQuarterWide
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
variable {p e : ℝ} {w : Trial15}

theorem trial_hubs (hp : 0<p) (hq : p<19/50) (l : outer15 w p p e) (k : inner15 w p p e) :
    ∀ u∈hubSet,energy w.plan p+p*e<energy u p := by
  intro u h
  obtain ⟨j,a,x,y,z,g,_,t⟩:=hub_cases h.1 h.2
  have m : w.cost p p+e<starC j p p a x y z := by
    cases j
    · exact l a x y z g
    · exact lt_trans k (mixed_early g hp.le hq)
  rw [t]
  linarith only [w.bound hp.le (by linarith : p≤1),mul_lt_mul_of_pos_left m hp]

theorem trial_wide (hp : 0<p) (hq : p≤1) (l : wide15 w p p e) :
    ∀ u∈wideSet,energy w.plan p+p*e<energy u p := by
  rintro u ⟨a,b,o,rfl⟩
  rw [(formula o p).2]
  linarith only [w.bound hp.le hq,mul_lt_mul_of_pos_left (l a b o) hp]

theorem first_bound (l : edge15≤p) (k : p≤9/50) :
    ∀ u∈hubSet,energy early15.plan p<energy u p := by
  have h : edge15<9/50:=by norm_num [edge15]
  have g:=trial_hubs (by unfold edge15 at l;linarith : 0<p) (by linarith)
    (outer_interp l k h checkStartHub checkBridgeHub checkTurnHub)
    (inner_interp l k h companionStartHub companionBridgeHub companionTurnHub)
  simpa only [mul_zero,add_zero] using g

theorem mid_bound (l : 9/50≤p) (k : p≤highCut) :
    ∀ u∈hubSet ∪ wideSet,energy mid15.plan p+p*(1/20000)<energy u p := by
  have h : 9/50<highCut:=by norm_num [highCut]
  have e : 0<p:=by linarith
  have g : p<19/50:=by linarith [cut_order]
  have r : wide15 mid15 p p (1/20000):=fun a b o=>wide_interp l k h a b
    (checkLeftWide a b o) (checkInsideWide a b o) (checkRightWide a b o)
  rintro u (z|z)
  · exact trial_hubs e g (outer_interp l k h checkLeftHub checkInsideHub checkRightHub)
      (inner_interp l k h companionLeftHub companionInsideHub companionRightHub) u z
  · exact trial_wide e (by linarith) r u z

theorem quarter_hubs15 : ∀ u∈hubSet,energy last15.plan (1/4)+153/1000000<energy u (1/4) := by
  intro u h
  have l:=trial_hubs (by norm_num) (by norm_num) checkNewQuarterHub companionNewQuarterHub u h
  linarith only [l]

theorem quarter_wide15 : ∀ u∈wideSet,energy last15.plan (1/4)+85/1000000<energy u (1/4) := by
  intro u h
  have l:=trial_wide (by norm_num) (by norm_num) checkNewQuarterWide u h
  linarith only [l]
#print axioms first_bound
#print axioms mid_bound
#print axioms quarter_hubs15
#print axioms quarter_wide15
end
end LimitPath
