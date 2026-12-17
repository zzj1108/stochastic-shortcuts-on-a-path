import Families
import Support
set_option autoImplicit false
set_option maxHeartbeats 16000000
namespace LimitPath
noncomputable section
variable {p a b c d : ℝ}

theorem small_gap {t : ℝ} (ht0 : 20710/100000≤t)
    (heq : 4*t^2+4*t-1=0) (hp : 0<p) (ht : p≤1/5) :
    starC false p p (-1263*p/50000 + t) (-48747*p/100000 - t + 1) (-307*p/12500 - t + 1) (30909*p/100000 - t + 1)+3/10000*p^2 <
    braidC p p (-7817*p/50000 + t) (9667*p/25000 + t) -
    (ba p p (-7817*p/50000 + t) (9667*p/25000 + t))^2 -
    (bb2 p p (-7817*p/50000 + t) (9667*p/25000 + t))^2 := by
  have h : 0≤1-5*p :=by linarith
  have c0 : 0<(7071955609799*t/10000000000 - 117142037629/800000000) :=by linarith only [ht0]
  have c1 : 0<(127964771803225463*t/187500000000000 - 203489198776314307/1440000000000000) :=by linarith only [ht0]
  have c2 : 0<(128592160733897747*t/195312500000000 - 1917118519138704465781223/14062500000000000000000) :=by linarith only [ht0]
  have c3 : 0<(39681430965228494359*t/62500000000000000 - 6162633120374006794800773/46875000000000000000000) :=by linarith only [ht0]
  have c4 : 0<(47811164746753757923*t/78125000000000000 - 7128491787758367768802723/56250000000000000000000) :=by linarith only [ht0]
  have c5 : 0<(172736131036717486949*t/292968750000000000 - 85852050263141308554426463/703125000000000000000000) :=by linarith only [ht0]
  have c6 : 0<(110888561228191143121*t/195312500000000000 - 34447518891617237243709223/292968750000000000000000) :=by linarith only [ht0]
  apply sub_pos.mp
  have z : (4*t^2+4*t-1)*(-42958617799*p^6/10000000000 + 27422241561*p^5/5000000000 - 4385397513*p^4/125000000 + 1426752929989*p^3/10000000000 - 695430405141*p^2/5000000000 - 172441*p/100000 + t^2*(-17*p^4/2 + 43*p^3 - 123*p^2/2 + 19*p - 5) + t*(347231*p^5/50000 + 821*p^4/500 - 2058153*p^3/25000 + 4581193*p^2/50000 + 13483*p/5000 - 5) + 5/4)=0 :=by rw [heq,zero_mul]
  have e :
    braidC p p (-7817*p/50000 + t) (9667*p/25000 + t) -
    (ba p p (-7817*p/50000 + t) (9667*p/25000 + t))^2 -
    (bb2 p p (-7817*p/50000 + t) (9667*p/25000 + t))^2 -
    (starC false p p (-1263*p/50000 + t) (-48747*p/100000 - t + 1) (-307*p/12500 - t + 1) (30909*p/100000 - t + 1)+3/10000*p^2) =
    p^2*(1*(5*p)^0*(1-5*p)^6*(7071955609799*t/10000000000 - 117142037629/800000000)+
      6*(5*p)^1*(1-5*p)^5*(127964771803225463*t/187500000000000 - 203489198776314307/1440000000000000)+
      15*(5*p)^2*(1-5*p)^4*(128592160733897747*t/195312500000000 - 1917118519138704465781223/14062500000000000000000)+
      20*(5*p)^3*(1-5*p)^3*(39681430965228494359*t/62500000000000000 - 6162633120374006794800773/46875000000000000000000)+
      15*(5*p)^4*(1-5*p)^2*(47811164746753757923*t/78125000000000000 - 7128491787758367768802723/56250000000000000000000)+
      6*(5*p)^5*(1-5*p)^1*(172736131036717486949*t/292968750000000000 - 85852050263141308554426463/703125000000000000000000)+
      1*(5*p)^6*(1-5*p)^0*(110888561228191143121*t/195312500000000000 - 34447518891617237243709223/292968750000000000000000)) := by
    unfold ba bb2 braidC symS symT symU lineS pairSum lineU charge
    simp only [starC,Bool.false_eq_true,if_false,part,gain]
    linarith only [z]
  rw [e]
  simp only [pow_zero,mul_one]
  positivity

theorem small_rate (hp : 0<p) (ht : p≤1/5) :
    ∃ u∈hubSet,∀ v∈wideSet,energy u p+3/10000*p^3<energy v p := by
  let t:=(Real.sqrt 2-1)/2
  have h0 : 20710/100000≤t :=by
    unfold t
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have h1 : t≤20711/100000 :=by
    unfold t
    nlinarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num),Real.sqrt_nonneg 2]
  have he : 4*t^2+4*t-1=0 :=by
    unfold t
    linarith [Real.sq_sqrt (show (0:ℝ)≤2 by norm_num)]
  have h : Ordered4 (-1263*p/50000 + t) (-48747*p/100000 - t + 1) (-307*p/12500 - t + 1) (30909*p/100000 - t + 1) := by
    unfold Ordered4
    constructor <;> repeat' first | constructor | linarith
  have g : admissible (-7817*p/50000 + t) (9667*p/25000 + t) :=by
    unfold admissible
    exact ⟨by linarith,by linarith,by linarith⟩
  refine ⟨_,outer_hub h,?_⟩
  rintro v ⟨x,y,o,rfl⟩
  rw [outer_cost h,(formula o p).2]
  linarith only [mul_lt_mul_of_pos_left ((small_gap h0 he hp ht).trans_le (support o g hp.le ht)) hp]

theorem small_dom (hp : 0<p) (ht : p≤1/5) : dominates hubSet wideSet p := by
  obtain ⟨u,k,e⟩:=small_rate hp ht
  refine ⟨u,k,?_⟩
  intro v o
  linarith only [e v o,show 0<3/10000*p^3 by positivity]
#print axioms small_rate
#print axioms small_gap
#print axioms small_dom

end
end LimitPath
