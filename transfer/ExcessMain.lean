import AllocationMain
set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace LimitPath
noncomputable section
namespace Excess36
open Split33 Spread32 Budget35
variable {p : Rate} {u : Trio}
theorem deficit_ext (h : Positive p) (b : totalRate p≤5/4) :
    0≤Budget35.deficit p ∧ Budget35.deficit p≤5/9*Budget35.spread p := by
  constructor
  · have v : 0≤p 0+4*(p 1+p 2):=by linarith only [h 0,h 1,h 2]
    unfold Budget35.deficit Budget35.mean totalRate
    linarith only [mul_nonneg (sq_nonneg (p 0-(p 1+p 2)/2)) v,
       mul_nonneg (h 0) (sq_nonneg (p 1-p 2))]
  · have g:=mul_le_mul_of_nonneg_right b (Budget35.spread_nonneg p)
    unfold Budget35.spread Budget35.mean totalRate pairMass at g
    unfold Budget35.deficit Budget35.spread Budget35.mean totalRate pairMass
    linarith only [schur (h 0) (h 1) (h 2),g]

theorem joint {s : ℝ} (a : 1≤s) (b : s≤5/4) (w : Win u (uniform s)) :
    S u ≤ 676/1000 ∧ S u+2*T u≤1686/1000 := by
  have h : s/3<1:=by linarith only [b]
  have j : 0<1-s/3:=by linarith
  let t:=odds17 (s/3)
  have tl : 1/2≤t:=(le_div_iff₀ j).mpr (by linarith only [a])
  have tu : t≤5/7:=(div_le_iff₀ j).mpr (by linarith only [b])
  have ht : 0<t:=by linarith only [tl]
  have v:= (diagonal_best s w).2 _ last15.valid
  rw [normE17 u h,normE17 last15.plan h,add_le_add_iff_left] at v
  have he : 0<expense17 (s/3):=by
    have : 0<s := by linarith
    unfold expense17;positivity
  have e:=le_of_mul_le_mul_left v he
  have cap : S u+t*T u≤59914/10^5+49181/10^5*t+5507/10^5*t^2 := by
    linarith only [e,witness17.1,mul_le_mul_of_nonneg_left witness17.2.1 ht.le,
      mul_le_mul_of_nonneg_left witness17.2.2 (sq_nonneg t),
      mul_le_mul_of_nonneg_left (all_open17 w.1) (sq_nonneg t)]
  have lo : 3*(19526/10^5)≤S u := by
    unfold S
    linarith only [one_num17 straight_area (valid_of_mem w.1 0),
      one_num17 straight_area (valid_of_mem w.1 1),one_num17 straight_area (valid_of_mem w.1 2)]
  have chord:=mul_nonneg (sub_nonneg.mpr tl) (sub_nonneg.mpr tu)
  have lim : T u≤550/1000 := by
    apply le_of_mul_le_mul_left _ ht
    linarith only [cap,chord,lo,tl,tu]
  constructor
  · linarith only [cap,chord,tl,tu,mul_le_mul_of_nonneg_left (double_open17 w.1) ht.le]
  · linarith only [cap,chord,tl,tu,mul_le_mul_of_nonneg_left lim (show 0≤2-t by linarith only [tu])]

theorem coefficients {s : ℝ} (a : 1≤s) (b : s≤5/4) (w : Win u (uniform s)) :
    1/300≤coeff2 u ∧ 1/300≤coeff2 u+5/9*coeff3 u := by
  obtain ⟨f,g⟩:=joint a b w
  unfold coeff2 coeff3
  constructor <;> linarith only [f,g,double_open17 w.1,all_open17 w.1]

theorem bound (h : Positive p) (b : totalRate p≤5/4) :
    Split33.value p+Budget35.spread p/300 ≤ Split33.value (uniform (totalRate p)) := by
  rcases le_total (totalRate p) 1 with l|l
  · exact upper_closed h l
  obtain ⟨v,w⟩:=winner (uniform (totalRate p))
  obtain ⟨a,c⟩:=coefficients l b w
  obtain ⟨m,n⟩:=deficit_ext h b
  rw [w.value_eq]
  linarith only [aggregate w.1 p,mul_le_mul_of_nonneg_right a (sub_nonneg.mpr n),
    mul_le_mul_of_nonneg_right c m]

theorem equality (h : Positive p) (b : totalRate p≤5/4) :
    Split33.value p=Split33.value (uniform (totalRate p)) ↔ Balanced p := by
  constructor
  · intro f
    apply (Budget35.spread_zero p).mp
    linarith only [f,bound h b,Budget35.spread_nonneg p]
  · intro e;rw [all_equal e]

#print axioms deficit_ext
#print axioms joint
#print axioms coefficients
#print axioms bound
#print axioms equality
end Excess36
end
end LimitPath
