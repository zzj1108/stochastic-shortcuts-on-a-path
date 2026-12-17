import Families
import Fence
import EdgeHub
import MixHub
import EndHub
import FarHub
import EdgeBraid
import MixBraid
import EndBraid
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p q a x y z : ℝ} {u : Trio}
theorem same_space (a p : ℝ) :
    braidC p p a ((1+a)/3)=treeC p p a := by
  unfold braidC symS symT symU pairSum treeC lineT gap3
  rw [show 1-(1+a)/3=(2-a)/3 by ring,show (1+a-(1+a)/3)/2=(1+a)/3 by ring,
    show (1-a-(1+a)/3)/2=(1-2*a)/3 by ring]
  ring

theorem early_form (hp : 0<p) (ht : p<19/50) (o : u∈hubSet)
    (h : ∀ v∈wideSet, energy u p≤energy v p) :
    ∃ a x y z, Ordered4 a x y z ∧ ∀ t,energy u t=area base+t*starC false t t a x y z := by
  obtain ⟨j,a,x,y,z,k,_,e⟩:=hub_cases o.1 o.2
  cases j
  · exact ⟨a,x,y,z,k,e⟩
  have g : admissible (3/20) ((1+3/20)/3):=by norm_num [admissible]
  have d:=h _ ⟨_,_,g,rfl⟩
  rw [e,(formula g p).2,same_space] at d
  exact False.elim (not_le.mpr (mixed_early k hp.le ht) (le_of_mul_le_mul_left (le_of_add_le_add_left d) hp))

theorem late_dom (hp : 19/50≤p) (hq : p<1) : dominates wideSet hubSet p := by
  have e : 0<p:=by linarith
  have r (b : ℝ) (h : 0≤b) (t : b≤1/2)
      (s : ∀ j a x y z, Ordered4 a x y z → treeC p p b+marginC p p<starC j p p a x y z) :
      dominates wideSet hubSet p := by
    have o : admissible b ((1+b)/3):=⟨h,by linarith,by linarith⟩
    refine ⟨_,⟨_,_,o,rfl⟩,?_⟩
    intro u k
    obtain ⟨j,a,x,y,z,l,_,m⟩:=hub_cases k.1 k.2
    rw [m,(formula o p).2,same_space]
    have d:=margin_pos hp hq
    rw [margin_eq] at d
    linarith only [d,mul_lt_mul_of_pos_left (s j a x y z l) e]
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


theorem early_end (hp : 1/5≤p) (hq : p≤lowCut) : dominates hubSet wideSet p := by
  have k : Ordered4 (20097487143/100000000000) (68466824089/100000000000)
      (78652335620/100000000000) (85856097976/100000000000) := by norm_num [Ordered4]
  refine ⟨_,outer_hub k,?_⟩
  rintro v ⟨b,d,g,rfl⟩
  rw [outer_cost k,(formula g p).2]
  exact add_lt_add_left (mul_lt_mul_of_pos_left (below_b hp hq (by norm_num [lowCut])
    (lowerEndBraid g) (lowerMixBraid g) (lowerEdgeBraid g)) (by linarith)) _

theorem exclude_upper (hp : highCut≤p) (hq : p<1) : dominates wideSet hubSet p := by
  rcases lt_or_ge p (19/50) with t|t
  · apply dominates_of_not wide_compact wide_exists
    rintro ⟨u,o,h⟩
    have e : 0<p:=by linarith [cut_order]
    obtain ⟨a,x,y,z,k,f⟩:=early_form e t o h
    have r {b d : ℝ} (g : admissible b d) (w : braidC p p b d<starC false p p a x y z) : False := by
      have l:=h _ ⟨_,_,g,rfl⟩
      rw [f,(formula g p).2] at l
      exact not_le.mpr w (le_of_mul_le_mul_left (le_of_add_le_add_left l) e)
    rcases le_total p (27/100) with v|v
    · apply r (b:=17307301117/100000000000) (d:=29280389301/100000000000) (by norm_num [admissible])
      exact below_h hp v (by norm_num [highCut]) (lowerEdgeHub k) (lowerMixHub k) (lowerEndHub k)
    · apply r (b:=1645/10000) (d:=3197/10000) (by norm_num [admissible])
      exact below_h v t.le (by norm_num) (middle_end.trans_lt (lowerEndHub k))
        (lowerFarHub k) (far_end.trans_lt (certLow false k))
  · exact late_dom t hq
#print axioms early_end
#print axioms exclude_upper
end
end LimitPath
