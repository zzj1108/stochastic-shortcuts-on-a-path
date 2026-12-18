import Budget35
set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace LimitPath
noncomputable section
namespace Budget35
open Split33 Spread32

variable {p : Rate} {u : Trio}
def coeff2 (u : Trio) := 1/3-2*S u/3+T u/3
def coeff3 (u : Trio) := U u-T u+S u-1/3

theorem aggregate (h : u∈box 3) (p : Rate) :
    Split33.value p+coeff2 u*spread p+coeff3 u*deficit p ≤
    cost u (uniform (totalRate p)) := by
  let i : Label18:=Equiv.swap 0 1
  let j : Label18:=Equiv.swap 1 2
  let k : Label18:=Equiv.swap 0 2
  have v (σ : Label18) : Split33.value p≤cost u (p ∘ σ) := by
    simpa only [value_perm] using value_le (p ∘ σ) h
  have e :
      cost u p+cost u (p ∘ i)+cost u (p ∘ j)+cost u (p ∘ k)+
        cost u (p ∘ (i.trans j))+cost u (p ∘ (j.trans i)) =
      6*(cost u (uniform (totalRate p))-coeff2 u*spread p-coeff3 u*deficit p) := by
    have e1 : i 2=2:=by decide
    have e2 : j 0=0:=by decide
    have e3 : k 1=1:=by decide
    simp only [cost,expected,Function.comp_apply,Equiv.trans_apply,e1,e2,e3,
      show i 0=1 by decide,show i 1=0 by decide,show j 1=2 by decide,show j 2=1 by decide,
      show k 0=2 by decide,show k 2=0 by decide]
    simp only [uniform,coeff2,coeff3,bill,data,S,T,spread,deficit,pairMass,mean,totalRate]
    ring
  linarith only [e,value_le p h,v i,v j,v k,v (i.trans j),v (j.trans i)]

theorem diagonal_best (s : ℝ) (w : Win u (uniform s)) : Best u (s/3) := by
  have f (v : Trio) : cost v (uniform s)=energy v (s/3) := by
    have g:=expansion v (s/3)
    unfold refCost S T at g
    rw [straight_area] at g
    simp only [cost,expected,uniform,bill,data]
    linarith only [g]
  exact ⟨w.1,fun v hv=>by rw [←f,←f];exact w.2 v hv⟩

theorem positive_coefficients {s : ℝ} (hs : 0<s) (bs : s≤1)
    (w : Win u (uniform s)) :
    1/300 ≤ coeff2 u ∧ 1/300 ≤ coeff2 u+4/9*coeff3 u := by
  have o:=diagonal_best s w
  have l : 0<s/3 := by positivity
  have h : s/3<1 := by linarith only [bs]
  have v:=score_bound17 (w:=u) (m:=0) w.1 l h (by simpa using o.2 _ last15.valid)
  have j : odds17 (s/3) ≤ 1/2 :=
    (div_le_iff₀ (show 0<1-s/3 by linarith)).mpr (by linarith)
  have g:=ceiling_mono17 (odds_range17 l (by linarith only [bs])).1 j
  unfold ceiling17 at g
  have a : S u ≤ 64649/100000 := by
    unfold ceiling17 at v
    linarith only [v,g]
  have d : T u≤S u := by
    unfold T S
    linarith only [cheaper (u:=u) (by decide : (0:Fin 3)∈[0,1]),
      cheaper (u:=u) (by decide : (2:Fin 3)∈[0,2]),
      cheaper (u:=u) (by decide : (1:Fin 3)∈[1,2])]
  unfold coeff2 coeff3
  constructor <;> linarith only [a,d,double_open17 w.1,all_open17 w.1]

theorem upper (h : Positive p) (b : totalRate p≤1) (s : 0<totalRate p) :
    Split33.value p+spread p/300 ≤ Split33.value (uniform (totalRate p)) := by
  obtain ⟨v,w⟩:=winner (uniform (totalRate p))
  obtain ⟨a,c⟩:=positive_coefficients s b w
  obtain ⟨m,n⟩:=deficit_range h b
  rw [w.value_eq]
  linarith only [aggregate w.1 p,
    mul_le_mul_of_nonneg_right a (sub_nonneg.mpr n),
    mul_le_mul_of_nonneg_right c m]

#print axioms aggregate
#print axioms positive_coefficients
#print axioms upper
end Budget35
end
end LimitPath
