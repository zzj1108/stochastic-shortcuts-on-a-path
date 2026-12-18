import Axis
import Expansion
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
def spanV (u : Trio) : Vec3 := fun i=>dt (u i)
def midV (u : Trio) : Vec3 := fun i=>dz (u i)
def fees (u : Trio) := fee (u 0) (u 1)+fee (u 0) (u 2)+fee (u 1) (u 2)
def excess (u : Trio) (p : ℝ) := approx u p+W*p^3
def arm (x : ℝ) : Edge := (A,B+x)
def fan (h : ℝ) : Trio := fun i=> if i=0 then arm (-h) else if i=1 then arm 0 else arm h
variable {u : Trio} {p : ℝ}

theorem decompose (u : Trio) (p : ℝ) :
    excess u p =
    p*aa*err (V*p) (spanV u) + p*bb*err (V*p) (midV u)+p^2*fees u := by
  unfold excess approx fees err spanV midV axis quadCost fee
  rw [constant_W]
  ring

theorem fee_nn (e f : Edge) : 0≤fee e f :=
  le_trans (by unfold mismatch;positivity) (fee_bound e f)
theorem fees_nn (u : Trio) : 0≤fees u :=
  add_nonneg (add_nonneg (fee_nn _ _) (fee_nn _ _)) (fee_nn _ _)
theorem min_excess (u : Trio) (hp : 0≤p) : 0≤excess u p := by
  have a : 0≤aa := by linarith [param.1]
  have b : 0≤bb := by linarith [param.2.2.1]
  rw [decompose]
  exact add_nonneg (add_nonneg (mul_nonneg (mul_nonneg hp a) (err_nn ..))
    (mul_nonneg (mul_nonneg hp b) (err_nn ..))) (mul_nonneg (sq_nonneg _) (fees_nn u))

theorem arm_dt (x : ℝ) : dt (arm x)=x := by unfold dt arm A B;simp only;ring
theorem arm_dz (x : ℝ) : dz (arm x)=x := by unfold dz arm A B;simp only;ring
theorem arm_ok {x : ℝ} (hp : SmallP p) (h : |x|≤p) : valid (arm x) ∧ radius (arm x)≤60*p := by
  have a:=basic
  have t:=abs_le.mp h
  have b:=hp.2
  rw [rad_eq,arm_dt,arm_dz,max_self]
  exact ⟨⟨by change 0≤A;linarith,by change A≤B+x;linarith,
    by change B+x≤1;linarith⟩,by linarith [hp.1]⟩

theorem fan_local (hp : SmallP p) : Localized (fan (V*p)) p := by
  have m := hp.1
  have t := mul_pos param.2.2.2.2.1 m
  have x : |V*p|≤p := by
    rw [abs_of_pos t];exact mul_le_of_le_one_left m.le param.2.2.2.2.2
  have q (i : Fin 3) : valid (fan (V*p) i) ∧ radius (fan (V*p) i)≤60*p := by
    unfold fan
    split
    · exact arm_ok hp (by rw [abs_neg];exact x)
    split
    · exact arm_ok hp (by rw [abs_zero];exact m.le)
    · exact arm_ok hp x
  exact ⟨mem_of_valid fun i=>(q i).1,fun i=>(q i).2⟩

theorem fan_zero (hp : 0≤p) : excess (fan (V*p)) p=0 := by
  have g := mul_nonneg param.2.2.2.2.1.le hp
  have h (x y : ℝ) : fee (arm x) (arm y)=0 :=
    aligned ((arm_dt _).trans (arm_dz _).symm) ((arm_dt _).trans (arm_dz _).symm)
  have a : fan (V*p) 0=arm (-(V*p)) := by simp [fan]
  have b : fan (V*p) 1=arm 0 := by simp [fan]
  have c : fan (V*p) 2=arm (V*p) := by simp [fan]
  rw [decompose]
  simp only [err,fees,spanV,midV,a,b,c,arm_dt,arm_dz,h,axis_zero g]
  ring

theorem optimized (hp : SmallP p) (hu : Best u p) :
    |refCost p-energy u p-W*p^3|≤4000000*p^4 ∧ excess u p≤8000000*p^4 := by
  have x := abs_le.mp (scaled_error hp (localized_opt hp hu))
  have y := abs_le.mp (scaled_error hp (fan_local hp))
  have a := hu.2 _ (fan_local hp).1
  have b := min_excess u hp.1.le
  have c := fan_zero hp.1.le
  unfold excess at b c ⊢
  rw [abs_le]
  exact ⟨⟨by linarith only [a,y,c],by linarith only [x,b]⟩,by linarith only [x,y,c,a]⟩

theorem opt_errors (hp : SmallP p) (hu : Best u p) :
    err (V*p) (spanV u) ≤ 32000000*p^3 ∧ err (V*p) (midV u) ≤ 32000000*p^3 ∧
    fees u ≤ 8000000*p^2 := by
  have t := (optimized hp hu).2
  rw [decompose] at t
  have g := hp.1
  have b := err_nn (V*p) (spanV u)
  have c := err_nn (V*p) (midV u)
  have d := mul_le_mul_of_nonneg_right param.1 (mul_nonneg g.le b)
  have e := mul_le_mul_of_nonneg_right param.2.2.1 (mul_nonneg g.le c)
  have z := mul_nonneg (sq_nonneg p) (fees_nn u)
  refine ⟨?_,?_,?_⟩
  · apply le_of_mul_le_mul_left _ g
    linarith only [t,d,e,z,mul_nonneg g.le c]
  · apply le_of_mul_le_mul_left _ g
    linarith only [t,d,e,z,mul_nonneg g.le b]
  · apply le_of_mul_le_mul_left _ (by positivity : 0<p^2)
    linarith only [t,d,e,mul_nonneg g.le c,mul_nonneg g.le b]
#print axioms decompose
#print axioms fan_zero
#print axioms optimized
#print axioms opt_errors
end
end LimitPath
