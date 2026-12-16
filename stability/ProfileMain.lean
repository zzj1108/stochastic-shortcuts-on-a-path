import Shape
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {p : ℝ} {u : Trio}

def NearPoint (e : Edge) (a b d : ℝ) := |e.1-a|≤d ∧ |e.2-b|≤d
def Wings (u : Trio) (h d : ℝ) := ∃ i j k, Order3 i j k ∧
    dt (u i) ≤ dt (u j) ∧ dt (u j) ≤ dt (u k) ∧ NearPoint (u j) A B d ∧
    ((NearPoint (u i) A (B-h) d ∧ NearPoint (u k) A (B+h) d) ∨
     (NearPoint (u i) (A+h) B d ∧ NearPoint (u k) (A-h) B d))

theorem point {e : Edge} {s t d : ℝ} (a : |dt e-s|≤d) (b : |dz e-t|≤d) :
    NearPoint e (A+(t-s)/2) (B+(s+t)/2) d := by
  unfold NearPoint A B
  unfold dt at a
  unfold dz at b
  constructor <;> rw [abs_le] <;> constructor <;> linarith only [abs_le.mp a,abs_le.mp b]

theorem wings_of_shape {h d : ℝ} (t : Aligned u h d) : Wings u h d := by
  obtain ⟨i,j,k,o,s1,s2,⟨a,b,c⟩,t⟩:=t
  have f (g : |dz (u j)|≤d) : NearPoint (u j) A B d := by
    simpa using point (e:=u j) (s:=0) (t:=0) (d:=d) (by simpa using b) (by simpa using g)
  rcases t with ⟨x,y,z⟩|⟨x,y,z⟩
  · refine ⟨i,j,k,o,s1,s2,f y,Or.inl ⟨?_,?_⟩⟩
    · have q := point (e:=u i) (s:=-h) (t:=-h) (d:=d) (by simpa using a) (by simpa using x)
      rw [show A+(-h- -h)/2=A by ring,show B+(-h+ -h)/2=B-h by ring] at q
      exact q
    · have q:=point c z
      rw [show A+(h-h)/2=A by ring,show B+(h+h)/2=B+h by ring] at q
      exact q
  · rw [abs_neg] at y
    refine ⟨i,j,k,o,s1,s2,f y,Or.inr ⟨?_,?_⟩⟩
    · rw [show -dz (u i)+h= -(dz (u i)-h) by ring,abs_neg] at x
      have q := point (e:=u i) (s:=-h) (t:=h) (d:=d) (by simpa using a) x
      rw [show A+(h- -h)/2=A+h by ring,show B+(-h+h)/2=B by ring] at q
      exact q
    · rw [show -dz (u k)-h= -(dz (u k)- -h) by ring,abs_neg] at z
      have q:=point c z
      rw [show A+(-h-h)/2=A-h by ring,show B+(h+ -h)/2=B by ring] at q
      exact q

theorem endpoint_profile (hp : SmallP p) (hu : Best u p) : Wings u (V*p) (width p) :=
  wings_of_shape (shape hp hu)

theorem sigma_ratio (hp : 0<p) : sigma p=p*Real.sqrt (32000000*p) := by
  unfold sigma
  rw [show 32000000*p^3=p^2*(32000000*p) by ring,Real.sqrt_mul (sq_nonneg p),
    Real.sqrt_sq_eq_abs,abs_of_pos hp]

theorem coeffs :
    2*V=(22*Real.sqrt 2-24)/7 ∧ W=(148-103*Real.sqrt 2)/7 := by
  unfold V W τ;constructor <;> ring

theorem same_optimizer {a c : ℝ} (ha : SmallP a) (hc : SmallP c) (hac : a≤c)
    (x : Best u a) (z : Best u c) :
    V*(1-a/c) ≤ 2*Real.sqrt (32000000*c) := by
  have h := abs_le.mp (diameter_bound ha x)
  have g := abs_le.mp (diameter_bound hc z)
  have l : sigma a≤sigma c :=
    Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ha.1.le hac 3) (by norm_num))
  rw [show V*(1-a/c)=V*(c-a)/c by field_simp [hc.1.ne']]
  apply (div_le_iff₀ hc.1).mpr
  rw [sigma_ratio hc.1] at g l
  linarith only [h,g,l]

theorem root_limit {q : ℕ→ℝ} (t : Tendsto q atTop (𝓝 0)) :
    Tendsto (fun i=>Real.sqrt (32000000*q i)) atTop (𝓝 0) := by
  simpa only [mul_zero,Real.sqrt_zero] using ((tendsto_const_nhds (x:=(32000000:ℝ))).mul t).sqrt

theorem profile_limits {q : ℕ→ℝ} {v : ℕ→Trio} (hp : ∀ j, 0<q j)
    (t : Tendsto q atTop (𝓝 0)) (hu : ∀ j, Best (v j) (q j)) :
    Tendsto (fun j=>diam (v j)/q j) atTop (𝓝 (2*V)) ∧
    Tendsto (fun j=>(refCost (q j)-energy (v j) (q j))/(q j)^3) atTop (𝓝 W) ∧
    Tendsto (fun j=>width (q j)/q j) atTop (𝓝 0) := by
  have ev := t.eventually_le_const (by norm_num : (0:ℝ)<1/1000)
  have w := root_limit t
  have b := (tendsto_const_nhds (x:=(2:ℝ))).mul w
  have m := (tendsto_const_nhds (x:=(4000000:ℝ))).mul t
  rw [mul_zero] at b m
  refine ⟨?_,?_,?_⟩
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j=>dist_nonneg) ?_ b
    filter_upwards [ev] with j hj
    have a:=diameter_bound ⟨hp j,hj⟩ (hu j)
    rw [sigma_ratio (hp j)] at a
    rw [Real.dist_eq,div_sub' (hp j).ne',abs_div,abs_of_pos (hp j),div_le_iff₀ (hp j),
      mul_comm (q j) (2*V)]
    exact a.trans_eq (by ring)
  · rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero' (Eventually.of_forall fun j=>dist_nonneg) ?_ m
    filter_upwards [ev] with j hj
    have a:=(optimized ⟨hp j,hj⟩ (hu j)).1
    have h:=pow_pos (hp j) 3
    rw [Real.dist_eq,div_sub' h.ne',abs_div,abs_of_pos h,div_le_iff₀ h,mul_comm (q j^3) W]
    exact a.trans_eq (by ring)
  · have r := ((tendsto_const_nhds (x:=(5:ℝ))).mul w).add
      ((tendsto_const_nhds (x:=(1600000000:ℝ))).mul t)
    rw [mul_zero,mul_zero,add_zero] at r
    refine r.congr' (Eventually.of_forall fun j=>?_)
    dsimp only [width,slack]
    rw [sigma_ratio (hp j)]
    field_simp [(hp j).ne']
    ring

theorem ratio_limit {a c : ℕ→ℝ} {v : ℕ→Trio} (hp : ∀ j, 0<a j)
    (le : ∀ j, a j≤c j) (t : Tendsto c atTop (𝓝 0))
    (x : ∀ j, Best (v j) (a j)) (z : ∀ j, Best (v j) (c j)) :
    Tendsto (fun j=>a j/c j) atTop (𝓝 1) := by
  have b := ((tendsto_const_nhds (x:=(2:ℝ))).mul (root_limit t)).div_const V
  rw [mul_zero,zero_div] at b
  rw [tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun j=>dist_nonneg) ?_ b
  filter_upwards [t.eventually_le_const (by norm_num : (0:ℝ)<1/1000)] with j hj
  have h := (hp j).trans_le (le j)
  have l := same_optimizer ⟨hp j,(le j).trans hj⟩ ⟨h,hj⟩ (le j) (x j) (z j)
  rw [Real.dist_eq,abs_of_nonpos (sub_nonpos.mpr ((div_le_one h).mpr (le j))),
    le_div_iff₀ param.2.2.2.2.1]
  linarith only [l]
def sideSpread (x : Vec3) := max |x 0-x 1| (max |x 0-x 2| |x 1-x 2|)

theorem fee_side (e f : Edge) :
    min |e.1-f.1| |e.2-f.2| ≤ 50 * fee e f := by
  let x := dt e-dt f
  let y := dz e-dz f
  have a : y-x=2*(e.1-f.1) := by unfold y x dz dt;ring
  have b : x+y=2*(e.2-f.2) := by unfold y x dz dt;ring
  have t := min_identity x y
  rw [a,b,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    ← mul_min_of_nonneg _ _ (by norm_num : (0:ℝ)≤2)] at t
  have z : mismatch e f=2*min |e.1-f.1| |e.2-f.2| := by
    rw [← t]
    change abs (|x|-|y|)=_
    rcases le_total |x| |y| with h|h
    · rw [min_eq_left h,sub_self,max_self,max_eq_right (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h,sub_self,max_self,max_eq_right (sub_nonneg.mpr h),abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  linarith only [z,fee_bound e f]

theorem side_triangle (x : Vec3) :
    sideSpread x ≤ |x 0-x 1|+|x 0-x 2| ∧
    sideSpread x ≤ |x 0-x 1|+|x 1-x 2| ∧
    sideSpread x ≤ |x 0-x 2|+|x 1-x 2| := by
  have a:=abs_sub_le (x 0) (x 2) (x 1)
  have b:=abs_sub_le (x 0) (x 1) (x 2)
  have c:=abs_sub_le (x 1) (x 0) (x 2)
  rw [abs_sub_comm (x 2) (x 1)] at a
  rw [abs_sub_comm (x 1) (x 0)] at c
  simp only [sideSpread,max_le_iff]
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,⟨?_,?_,?_⟩⟩ <;>
    linarith only [a,b,c,abs_nonneg (x 0-x 1),abs_nonneg (x 0-x 2),abs_nonneg (x 1-x 2)]

theorem three_pairs (x y : Vec3) :
    min (sideSpread x) (sideSpread y) ≤ min |x 0-x 1| |y 0-y 1| +
      min |x 0-x 2| |y 0-y 2| + min |x 1-x 2| |y 1-y 2| := by
  obtain ⟨a,b,c⟩:=side_triangle x
  obtain ⟨d,e,f⟩:=side_triangle y
  have m:=min_le_left (sideSpread x) (sideSpread y)
  have n:=min_le_right (sideSpread x) (sideSpread y)
  simp only [min_def |x 0-x 1|,min_def |x 0-x 2|,min_def |x 1-x 2|]
  split_ifs <;> linarith only [a,b,c,d,e,f,m,n,abs_nonneg (x 0-x 1),abs_nonneg (x 0-x 2),
    abs_nonneg (x 1-x 2),abs_nonneg (y 0-y 1),abs_nonneg (y 0-y 2),abs_nonneg (y 1-y 2)]

theorem tight_side (hp : SmallP p) (hu : Best u p) :
    min (sideSpread (fun i=>(u i).1)) (sideSpread (fun i=>(u i).2)) ≤ 400000000*p^2 := by
  apply (three_pairs _ _).trans
  have h:=(opt_errors hp hu).2.2
  unfold fees at h
  linarith only [h,fee_side (u 0) (u 1),fee_side (u 0) (u 2),fee_side (u 1) (u 2)]

#print axioms tight_side
#print axioms endpoint_profile
#print axioms coeffs
#print axioms same_optimizer
#print axioms profile_limits
#print axioms ratio_limit
end
end LimitPath
