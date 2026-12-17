import Axis24
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}

variable {e f : Edge}
def Pair24 (u : Trio) (r : ℝ) := ∃ i j, i≠j ∧ |(u i).1-(u j).1|≤r ∧ |(u i).2-(u j).2|≤r
def price24 (p r : ℝ) := p*(aa+bb)/2*(max 0 (V*p-r))^2

theorem budget24 (a0 : |e.1-f.1|≤r) (b0 : |e.2-f.2|≤r) :
    |dt e-dt f|+|dz e-dz f|≤2*r := by
  unfold dt dz
  rw [abs_le] at a0 b0
  rcases le_total 0 (e.2-e.1-τ-(f.2-f.1-τ)) with m|m <;>
    rcases le_total 0 (e.1+e.2-1-(f.1+f.2-1)) with n|n <;>
    simp only [abs_of_nonneg,abs_of_nonpos,m,n] <;> linarith

theorem balance24 : 0≤aa-bb ∧ (aa-bb)*V≤2*(aa*V-m1) := by
  constructor
  · unfold aa bb;linarith only [tau_bounds]
  · have t : m1≤2*m2:=by unfold m1 m2;linarith only [tau_bounds]
    linarith only [weight.1,t]

theorem compensate24 (hp : 0≤p) (z : 0≤r) (g : r≤V*p)
    (hx : x=|dt e-dt f|) (hy : y=|dz e-dz f|) (m : x+y≤2*r) :
    0≤aa*(V*p-r)*(r-x)+bb*(V*p-r)*(r-y)+p*fee e f := by
  have b0 : 0≤bb:=by linarith only [param.2.2.1]
  have k:=mul_nonneg (mul_nonneg b0 (sub_nonneg.mpr g)) (show 0≤2*r-x-y by linarith)
  rcases le_total x r with q0|q0
  · linarith only [k,mul_nonneg hp (fee_nn e f),
      mul_nonneg (mul_nonneg balance24.1 (sub_nonneg.mpr g)) (sub_nonneg.mpr q0)]
  have u0 : y≤x:=by linarith
  have w : fee e f=(aa*V-m1)*(x-y) := by
    unfold fee
    rw [reduced,← hx,← hy,min_eq_right u0]
    linarith only [congrArg (fun t0 : ℝ=>t0*y) weight.1]
  rw [w]
  have n:=mul_le_mul_of_nonneg_right balance24.2 (mul_nonneg hp (sub_nonneg.mpr q0))
  have d0 : 0≤aa*V-m1:=by linarith only [weight.2.1]
  linarith only [k,n,mul_nonneg (mul_nonneg hp d0) (show 0≤2*r-x-y by linarith),
    mul_nonneg (mul_nonneg balance24.1 z) (sub_nonneg.mpr q0)]

theorem pair_lower24 (hp : 0≤p) (z : 0≤r) (k0 : Pair24 u r) :
    price24 p r≤excess u p := by
  unfold price24
  rcases le_total (V*p) r with g|g
  · rw [max_eq_left (sub_nonpos.mpr g)]
    simpa using min_excess u hp
  obtain ⟨i,j,ne,l,m⟩:=k0
  rw [max_eq_right (sub_nonneg.mpr g),decompose]
  have x0:=pair_err24 (spanV u) g ne
  have y0:=pair_err24 (midV u) g ne
  have t:=compensate24 hp z g rfl rfl (budget24 l m)
  have b0 : 0≤bb:=by linarith only [param.2.2.1]
  have a0 : 0≤aa:=by linarith only [param.1]
  simp only [spanV,midV] at x0 y0 ⊢
  linarith only [mul_le_mul_of_nonneg_left x0 (mul_nonneg hp a0),
    mul_le_mul_of_nonneg_left y0 (mul_nonneg hp b0),mul_nonneg hp t,
    mul_le_mul_of_nonneg_left (pair_fee24 u ne) (sq_nonneg p)]

#print axioms compensate24
#print axioms pair_lower24
end
end LimitPath
