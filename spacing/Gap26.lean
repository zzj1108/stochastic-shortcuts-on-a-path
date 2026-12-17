import Cap24
import Alignment
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology

variable {e f : Edge}
theorem compensate26 (hp : 0≤p) (z : 0≤r) (g : r≤V*p)
    (hx : x=|dt e-dt f|) (hy : y=|dz e-dz f|) (m : x+y≤2*r) :
    0≤aa*(V*p-r)*(r-x)+bb*(V*p-r)*(r-y)+p*fee e f/2 := by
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
  have t : (aa-bb)*V≤aa*V-m1 := by
    have l0:=mul_le_mul_of_nonneg_right param.2.2.1 param.2.2.2.2.1.le
    unfold V m1 at *
    linarith only [l0,tau_bounds]
  have n:=mul_le_mul_of_nonneg_right t (mul_nonneg hp (sub_nonneg.mpr q0))
  have d0 : 0≤aa*V-m1:=by linarith only [weight.2.1]
  linarith only [k,n,mul_nonneg (mul_nonneg hp d0) (show 0≤2*r-x-y by linarith),
    mul_nonneg (mul_nonneg balance24.1 z) (sub_nonneg.mpr q0)]



def gap26 (h r : ℝ) (w : Vec3) (i j : Fin 3) :=
  err h w-(h-r)^2/2-(h-r)*(r-|w i-w j|)

def loss26 (u : Trio) (p r : ℝ) := excess u p-price24 p r

theorem strong26 (hp : 0≤p) (z : 0≤r) (g : r≤V*p)
    (ne : i≠j) (l : |(u i).1-(u j).1|≤r) (m : |(u i).2-(u j).2|≤r) :
    p/4*(gap26 (V*p) r (spanV u) i j +gap26 (V*p) r (midV u) i j)+p^2/2*fees u≤loss26 u p r := by
  have k0 (w : Vec3) : 0≤gap26 (V*p) r w i j := by
    unfold gap26
    linarith only [pair_err24 w g ne]
  have f:=mul_le_mul_of_nonneg_right param.1 (mul_nonneg hp (k0 (spanV u)))
  have b:=mul_le_mul_of_nonneg_right param.2.2.1 (mul_nonneg hp (k0 (midV u)))
  have t:=compensate26 hp z g rfl rfl (budget24 l m)
  rw [loss26,decompose,price24,max_eq_right (sub_nonneg.mpr g)]
  simp only [gap26,spanV,midV] at f b ⊢
  linarith only [f,b,mul_nonneg hp t,mul_le_mul_of_nonneg_left (pair_fee24 u ne) (sq_nonneg p)]

theorem small_loss26 (hp : SmallP p) (z : 0≤r) (o : BestCap24 u p r) :
    loss26 u p r≤8000000*p^4 ∧ Localized u p := by
  have l0:=o.2 _ (flat24 z)
  rw [repeated] at l0
  have h0:=cheap_local24 hp o.1.1 l0
  refine ⟨?_,h0⟩
  unfold loss26 excess
  linarith only [abs_le.mp (cap_error24 hp z o),abs_le.mp (scaled_error hp h0)]

#print axioms strong26
end
end LimitPath
