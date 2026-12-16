import ScaleLaw
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
def curve (x y z p : ℝ) := (1-p)^2*x+p*(1-p)*y+p^2*z
def bend (u w : Trio) := T u-T w-(S u-S w)-(U u-U w)
theorem profile (u w : Trio) (p : ℝ) :
    energy u p-energy w p = p*curve (S u-S w) (T u-T w) (U u-U w) p := by
  unfold curve
  linarith only [expansion u p,expansion w p]

theorem compare_list (u w : Trio) (l : Labels) :
    score u l - score w l ≤ total (fun j=>delta (u j) (w j)) l := by
  have h : shift u w = fun j=>delta (u j) (w j) := by
    funext j;unfold shift delta;rw [abs_sub_comm (w j).1]
  rw [← h]
  exact sub_le_iff_le_add'.mpr (area_le (regular _ _ le_rfl) (regular _ _ le_rfl)
    (state_shift u w l le_rfl))

theorem bend_bound (u w : Trio) : bend u w ≤ 4*motion u w := by
  have x (i : Fin 3) : single (w i)-single (u i)≤delta (u i) (w i) := by
    have h := compare_list w u [i]
    simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
    rw [delta_sym];exact h
  have h := compare_list u w [0,1]
  have j := compare_list u w [0,2]
  have k := compare_list u w [1,2]
  have l := compare_list w u [0,1,2]
  have t : shift u w = fun i=>delta (u i) (w i) := by
    funext i;unfold shift delta;rw [abs_sub_comm (w i).1]
  unfold bend T S U motion
  rw [t,show List.finRange 3=[0,1,2] from rfl]
  simp only [total,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h j k l ⊢
  rw [delta_sym (w 0),delta_sym (w 1),delta_sym (w 2)] at l
  linarith only [h,j,k,l,x 0,x 1,x 2]

theorem interpolation {a b c x y z : ℝ} (ha : a<b) (hc : b<c)
    (m : curve x y z a≤0) (n : curve x y z c≤0) :
    curve x y z b ≤ (b-a)*(c-b)*(y-x-z) := by
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (ha.trans hc))
  unfold curve at *
  linarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr ha.le) n,
    mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hc.le) m]

theorem signs {a b c x y z : ℝ} (ha : 0<a) (hab : a<b) (hbc : b<c) (hc : c≤1)
    (m : curve x y z a≤0) (n : curve x y z c≤0) (r : 0<curve x y z b) :
    x<0 ∧ 0<y ∧ z≤0 ∧ (c<1 → z<0) := by
  have v := interpolation hab hbc m n
  have q : 0<y-x-z := pos_of_mul_pos_right (r.trans_le v)
    (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hbc.le))
  have hb := ha.trans hab
  have k : 0<1-b := by linarith
  have e : 0≤1-c := sub_nonneg.mpr hc
  have f : (b-a)*x+a*curve x y z b+(y-x-z)*a*b*(b-a)=b*curve x y z a := by
    unfold curve;ring
  have g : (c-b)*z+(1-c)*curve x y z b+(y-x-z)*(1-b)*(1-c)*(c-b)=(1-b)*curve x y z c := by
    unfold curve;ring
  have A := sub_pos.mpr hab
  have B := sub_pos.mpr hbc
  have X : x<0 := by
    by_contra! t
    linarith only [f,mul_nonpos_of_nonneg_of_nonpos hb.le m,
      show 0≤(b-a)*x by positivity,mul_pos ha r,show 0<(y-x-z)*a*b*(b-a) by positivity]
  have Z : z≤0 := by
    by_contra! t
    linarith only [g,mul_nonpos_of_nonneg_of_nonpos k.le n,
      mul_pos B t,mul_nonneg e r.le,show 0≤(y-x-z)*(1-b)*(1-c)*(c-b) by positivity]
  refine ⟨X,?_,Z,?_⟩
  · by_contra! t
    unfold curve at r
    linarith only [r,mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (1-b)) X.le,
      mul_nonpos_of_nonneg_of_nonpos (mul_nonneg hb.le k.le) t,
      mul_nonpos_of_nonneg_of_nonpos (sq_nonneg b) Z]
  · intro hc'
    by_contra! t
    linarith only [g,mul_nonpos_of_nonneg_of_nonpos k.le n,
      mul_nonneg B.le t,mul_pos (sub_pos.mpr hc') r,show 0≤(y-x-z)*(1-b)*(1-c)*(c-b) by positivity]

theorem losses {u w : Trio} {a b c d : ℝ} (ha : 0<a) (hab : a<b)
    (hbc : b<c) (hc : c≤1) (hd : 0<d) (x : Best u a) (z : Best u c)
    (hw : w∈box 3) (loss : energy w b+d≤energy u b) :
    S u<S w ∧ T w<T u ∧ U u≤U w ∧ (c<1 → U u<U w) ∧
    d≤4*b*(b-a)*(c-b)*motion u w := by
  let F := curve (S u-S w) (T u-T w) (U u-U w)
  have l (p : ℝ) (h : 0<p) (opt : Best u p) : F p≤0 := by
    apply nonpos_of_mul_nonpos_right _ h
    rw [show p*F p=energy u p-energy w p from (profile u w p).symm]
    exact sub_nonpos.mpr (opt.2 _ hw)
  have m := l a ha x
  have n := l c (ha.trans (hab.trans hbc)) z
  have hb := ha.trans hab
  have g : d≤b*F b := by rw [show b*F b=_ from (profile u w b).symm];linarith only [loss]
  have r := pos_of_mul_pos_right (hd.trans_le g) hb.le
  obtain ⟨i,j,k,t⟩ := signs ha hab hbc hc m n r
  refine ⟨sub_neg.mp i,sub_pos.mp j,sub_nonpos.mp k,fun h=>sub_neg.mp (t h),?_⟩
  have y : F b ≤ (b-a)*(c-b)*bend u w := interpolation hab hbc m n
  have e := y.trans (mul_le_mul_of_nonneg_left (bend_bound u w)
    (mul_nonneg (sub_nonneg.mpr hab.le) (sub_nonneg.mpr hbc.le)))
  linarith only [g,mul_le_mul_of_nonneg_left e hb.le]
#print axioms profile
#print axioms bend_bound
#print axioms signs
#print axioms losses
end
end LimitPath
