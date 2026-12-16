import SkewCost
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b p : ℝ} {m : D}

def skewLinear (a b : ℝ) := (1+a-3*b)^2+8*a*(1+a-3*b)+8*a^2
def skewQuad (a b p : ℝ) := 9*a*p^2-9*a*p+6*a-23*b*p^2+27*b*p-10*b+9*p^2-11*p+6

theorem skew_delta (a b p t : ℝ) :
    braidC p p a b-skewC p p a (b-t) (1-b-t) (1-a) =
      t/4*(p*(1-p)*skewLinear a b-t*skewQuad a b p+3*p*(1-p)*t^2) := by
  unfold skewC shortT thetaCost selfCost outerPair crossCost flange tent
  unfold braidC symS symT symU lineS lineU pairSum charge part gain skewLinear skewQuad
  ring

theorem skewQuad_bound (o : admissible a b) (hp : 0≤p) (hq : p≤1) :
    skewQuad a b p≤50 := by
  obtain ⟨h,j,k⟩:=o
  have g : b≤1/2:=by linarith
  have f:=h.trans j
  have z : p^2≤1:=by nlinarith
  have l:=mul_le_mul_of_nonneg_left z h
  have t:=mul_le_mul_of_nonneg_left hq f
  unfold skewQuad
  linarith only [h,j,g,f,hp,z,l,t,mul_nonneg h hp,mul_nonneg f (sq_nonneg p)]

theorem escape (o : admissible a b) (j : a<b) (h : 0<skewLinear a b)
    (hp : 0<p) (hq : p<1) :
    ∃ t : ℝ, 0<t ∧ t<b-a ∧ shortLeft a (b-t) (1-b-t) (1-a) ∧
      energy (braid a (b-t) (1-b-t) (1-a)) p<energy (strip a b) p := by
  let r:=p*(1-p)*skewLinear a b
  have hr : 0<r:=mul_pos (mul_pos hp (sub_pos.mpr hq)) h
  let t:=min ((b-a)/2) (r/100)
  have ht : 0<t:=lt_min (by linarith) (by linarith)
  have tt : t<b-a:=(min_le_left _ _).trans_lt (by linarith)
  have l : t≤r/100:=min_le_right _ _
  have v : shortLeft a (b-t) (1-b-t) (1-a) := by
    obtain ⟨k,w,y⟩:=o
    unfold shortLeft Ordered4
    exact ⟨⟨k,by linarith,by linarith,by linarith,by linarith⟩,by linarith,by linarith⟩
  refine ⟨t,ht,tt,v,?_⟩
  rw [(formula o p).2]
  apply (skew_bound v hp.le hq.le).2.trans_lt
  apply add_lt_add_left
  apply mul_lt_mul_of_pos_left _ hp
  apply sub_pos.mp
  rw [skew_delta]
  apply mul_pos (by positivity)
  change 0<r-t*skewQuad a b p+3*p*(1-p)*t^2
  have k:=mul_le_mul_of_nonneg_left (skewQuad_bound o hp.le hq.le) ht.le
  have e : 0≤3*p*(1-p)*t^2:=mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.mpr hq.le)) (sq_nonneg _)
  linarith only [k,hr,l,e]
#print axioms skew_delta
#print axioms escape
end
end LimitPath
