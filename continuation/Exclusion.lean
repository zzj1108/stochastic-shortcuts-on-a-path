import HubCases
import SquaresLow
import SquaresMid
import SquaresHigh
import SquaresTail
import Tangent
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p : ℝ} {u : Trio}

theorem defeats_hubs (hp : 19/50≤p) (hq : p<1) :
    ∃ w : Trio,w∈box 3 ∧ ∀ u : Trio, u∈box 3 → HasHub u → energy w p+margin p<energy u p := by
  have e : 0<p:=by linarith
  have r (b : ℝ) (h : 0≤b) (t : b≤1/2)
      (s : ∀ j a x y z, Ordered4 a x y z → treeC p p b+marginC p p<starC j p p a x y z) :
      ∃ w : Trio,w∈box 3 ∧ ∀ u : Trio, u∈box 3 → HasHub u → energy w p+margin p<energy u p := by
    obtain ⟨w,f,g⟩:=tree_trial h t e.le hq.le
    refine ⟨w,f,?_⟩
    intro u o k
    obtain ⟨j,a,x,y,z,l,_,m⟩:=hub_cases o k
    rw [m]
    rw [margin_eq]
    linarith only [g,mul_lt_mul_of_pos_left (s j a x y z l) e]
  rcases lt_or_ge p (7/10) with a|a
  · apply r (3/20) (by norm_num) (by norm_num)
    intro j b x y z k
    apply interpolateGap hp a
    · apply lt_of_le_of_lt _ (certLow j k)
      norm_num [marginC,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
    · apply le_trans _ (certMid j k).le
      norm_num [marginC,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
    · apply le_trans _ (certHigh j k).le
      norm_num [marginC,treeC,lineS,lineT,lineU,part,gain,charge,gap3]
  · apply r cutA (by linarith [cut_bounds]) (by linarith [cut_bounds])
    intro j b x y z k
    exact interpolateGap a hq (last_two.1.trans_lt (certHigh j k))
      (last_two.2.trans (certTail j k).le) (by simpa [marginC] using certOne j k)

theorem no_hub (hp : 19/50≤p) (hq : p<1) (o : Best u p) : ¬HasHub u := by
  obtain ⟨w,g,r⟩:=defeats_hubs hp hq
  intro s
  linarith only [r u o.1 s,o.2 w g,margin_pos hp hq]
#print axioms defeats_hubs
#print axioms no_hub
end
end LimitPath
