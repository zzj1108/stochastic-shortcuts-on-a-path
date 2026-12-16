import Envelope20
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section

theorem radii20 {N h m : ℝ} (n : 5 ≤ N) (s : N*h^2≤35000000)
 (j : m ≤ 30) :
 0 ≤ 4/Real.sqrt N ∧ 0 ≤ 33000/Real.sqrt N ∧
 12/N ≤ (4/Real.sqrt N)^2 ∧ 12/N+h^2*m ≤ (33000/Real.sqrt N)^2 := by
 have u : 0<N:=by linarith
 refine ⟨by positivity,by positivity,?_,?_⟩
 · rw [div_pow,Real.sq_sqrt u.le]
   exact div_le_div_of_nonneg_right (by norm_num) u.le
 · rw [div_pow,Real.sq_sqrt u.le,le_div_iff₀ u,add_mul,div_mul_cancel₀ _ u.ne']
   linarith only [s,mul_le_mul_of_nonneg_left j (mul_nonneg u.le (sq_nonneg h))]

theorem decay20 {N m : ℝ} (n : 5 ≤ N)
 (L : m≤54000*(4/Real.sqrt N)+54000*(33000/Real.sqrt N)+26*(1/N)) :
 m*Real.sqrt N ≤ 1800000000 := by
 have u : 0<N:=by linarith
 have v : 0<Real.sqrt N := Real.sqrt_pos.2 u
 have t : Real.sqrt N≤N := by
   nlinarith only [v.le,Real.sq_sqrt u.le,n,mul_nonneg u.le (show 0≤N-1 by linarith)]
 have g : 1/N*Real.sqrt N≤1 := by
   rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ u,one_mul]
   exact t
 linarith only [mul_le_mul_of_nonneg_right L v.le,div_mul_cancel₀ (4:ℝ) v.ne',
   div_mul_cancel₀ (33000:ℝ) v.ne',g]

theorem cubic_hit20 {a b c m d N : ℝ} (n : 5≤N) (ha : 0<a) (i : a<b) (j : b<c)
 (k : c≤1) (h : N*(c-a)^2≤35000000)
 (t : d ≤ b*(b-a)*(c-b)*m) (f : m*Real.sqrt N ≤ 1800000000) :
 d*Real.sqrt N ≤ 1800000000*b*(b-a)*(c-b) ∧
 d*Real.sqrt N*N ≤ 15750000000000000 := by
 have r:=ha.trans i
 have x:=sub_pos.mpr i
 have y:=sub_pos.mpr j
 have u : d*Real.sqrt N ≤ 1800000000*b*(b-a)*(c-b) := by
   linarith only [mul_le_mul_of_nonneg_right t (Real.sqrt_nonneg N),
     mul_le_mul_of_nonneg_left f (show 0≤b*(b-a)*(c-b) by positivity)]
 have v : d*Real.sqrt N ≤ 450000000*(c-a)^2 := by
   linarith only [u,mul_le_mul_of_nonneg_right (j.le.trans k) (mul_nonneg x.le y.le),
    sq_nonneg (c-b-(b-a))]
 exact ⟨u,by linarith only [mul_le_mul_of_nonneg_right v (show 0≤N by linarith),h]⟩

theorem width_num20 {p r N : ℝ} (n : 0<N)
 (m : (r-p)^2/400 ≤ 401*(12/N)+45/N) : N*(r-p)^2 ≤ 1942800 := by
 linarith only [mul_le_mul_of_nonneg_right m n.le,div_mul_cancel₀ (12:ℝ) n.ne',div_mul_cancel₀ (45:ℝ) n.ne']

#print axioms cubic_hit20
#print axioms decay20
end
end LimitPath
