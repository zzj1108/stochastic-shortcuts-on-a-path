import Barriers
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p q a x y z b d : ℝ}

theorem ref_upper (t : lowCut≤p) (r : p≤highCut) : hRef p p≤fence p ∧ bRef p p≤fence p := by
  have s:=mul_nonneg (sub_nonneg.mpr t) (sub_nonneg.mpr r)
  have h:=sq_nonneg (p-lowCut)
  simp only [highCut,lowCut] at s t r
  unfold lowCut at h
  unfold hRef bRef fence braidC symS symT symU lineS lineU pairSum charge
  simp only [starC,Bool.false_eq_true,if_false,part,gain]
  constructor <;> linarith only [s,t,r,h]

theorem fence_up {F : ℝ→ℝ} {i j k : ℝ} (form : ∀ r,F r=i+r*j+r*r*k)
    (hk : k≤1) (lt : p<q) (g : F q≤fence q) {t : ℝ} (m : q<t)
    (e : (t-p)*(t-q)≤1/5000000) (s : fence t+1/5000000<F t) :
    F p-fence p<F q-fence q := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr m).le
  have v : (t-p)*(t-q)*k≤1/5000000 :=
    (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr (lt.trans m).le) (sub_nonneg.mpr m.le)) hk).trans e
  have z:=mul_lt_mul_of_pos_left (show (t-p)*(t-q)*k<F t-fence t-(F q-fence q) by
    linarith only [v,g,s]) (sub_pos.mpr lt)
  simp only [form,fence] at z ⊢
  linarith only [z]

theorem fence_down {F : ℝ→ℝ} {i j k : ℝ} (form : ∀ r,F r=i+r*j+r*r*k)
    (hk : k≤1) (lt : p<q) (g : F p≤fence p) {t : ℝ} (m : t<p)
    (e : (p-t)*(q-t)≤1/5000000) (s : fence t+1/5000000<F t) :
    F q-fence q<F p-fence p := by
  apply lt_of_mul_lt_mul_left _ (sub_pos.mpr m).le
  have v : (p-t)*(q-t)*k≤1/5000000 :=
    (mul_le_of_le_one_right (mul_nonneg (sub_nonneg.mpr m.le) (sub_nonneg.mpr (m.trans lt).le)) hk).trans e
  have z:=mul_lt_mul_of_pos_left (show (p-t)*(q-t)*k<F t-fence t-(F p-fence p) by
    linarith only [v,g,s]) (sub_pos.mpr lt)
  simp only [form,fence] at z ⊢
  linarith only [z]
#print axioms ref_upper
end
end LimitPath
