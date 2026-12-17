import Alignment
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p r : ℝ} {u : Trio}

theorem fit_trial (hp : Narrow p) (g : NearLeft u) (b : 0≤r)
    (t : err (V*p) (spanV u)≤r^2) (m : err (V*p) (midV u)≤r^2) :
    ∃ v, CloseTo v p ∧ Steps u v (3*r+200*fees u) ∧ excess v p=0 := by
  obtain ⟨i,j,k,q,_,_,l,s,z⟩:=err_fit _ b t
  let w : Vec3:=fun n=>if n=i then -(V*p) else if n=j then 0 else V*p
  have wi : w i= -(V*p):=by simp [w]
  have wj : w j=0:=by simp [w,q.1.symm]
  have wk : w k=V*p:=by simp [w,q.2.1.symm,q.2.2.symm]
  have a:=mul_nonneg param.2.2.2.2.1.le hp.1.le
  have d:=mul_le_of_le_one_left hp.1.le param.2.2.2.2.2
  let v : Trio:=fun n=>arm (w n)
  refine ⟨v,close_mem hp.small ?_,?_,?_⟩
  · intro n
    simp only [v,rad_eq,arm_dt,arm_dz,max_self]
    rcases cover3 i j k n q with rfl|rfl|rfl
    · rw [wi,abs_neg,abs_of_nonneg a];linarith
    · rw [wj,abs_zero];linarith
    · rw [wk,abs_of_nonneg a];linarith
  · intro n
    apply align_arm g a b t m
    rcases cover3 i j k n q with rfl|rfl|rfl
    · rw [wi,sub_neg_eq_add];exact l
    · rw [wj,sub_zero];exact s
    · rw [wk];exact z
  · have f : Common v:=Or.inl (fun _=>rfl)
    rw [decompose,common_fees f,axis_perm _ (spanV v) q,axis_perm _ (midV v) q]
    simp only [spanV,midV,v,arm_dt,arm_dz,wi,wj,wk,axis_zero a]
    ring

def fitRadius (u : Trio) (p : ℝ) := Real.sqrt (4*excess u p/p)
theorem radius_id (h : 0<p) (u : Trio) : p*fitRadius u p^2=4*excess u p := by
  have c:=min_excess u h.le
  unfold fitRadius
  rw [Real.sq_sqrt (by positivity),mul_div_cancel₀ _ h.ne']

theorem from_radius (hp : 0<p) (u : Trio) :
    err (V*p) (spanV u)≤fitRadius u p^2 ∧ err (V*p) (midV u)≤fitRadius u p^2 ∧
    4*p*fees u≤fitRadius u p^2 := by
  have t:=radius_id hp u
  rw [decompose] at t
  have b:=mul_nonneg hp.le (err_nn (V*p) (spanV u))
  have c:=mul_nonneg hp.le (err_nn (V*p) (midV u))
  have d:=mul_le_mul_of_nonneg_right param.1 b
  have e:=mul_le_mul_of_nonneg_right param.2.2.1 c
  have z:=mul_nonneg (sq_nonneg p) (fees_nn u)
  refine ⟨?_,?_,?_⟩ <;> apply le_of_mul_le_mul_left _ hp <;> linarith only [t,d,e,z,b,c]

theorem adapt (hp : Narrow p) (o : Best u p) (g : NearLeft u) :
    fitRadius u p ≤ 72000*p^2 := by
  have h:=hp.1
  have m : 0≤fitRadius u p:=Real.sqrt_nonneg _
  obtain ⟨a,b,c⟩:=from_radius h u
  obtain ⟨v,j,k,l⟩:=fit_trial hp g m a b
  have s:=compare_excess hp.small (hp.loc o) j k o
  rw [l] at s
  have e : (1-1120000*p)*fitRadius u p^2≤67200*p^2*fitRadius u p := by
    apply le_of_mul_le_mul_left _ h
    linarith only [s,radius_id h u,mul_le_mul_of_nonneg_left c (sq_nonneg p)]
  rcases m.eq_or_lt with y|y
  · rw [← y];positivity
  apply le_of_mul_le_mul_right _ y
  linarith only [e,mul_le_mul_of_nonneg_right hp.2 (sq_nonneg (fitRadius u p)),sq_nonneg (fitRadius u p)]
#print axioms fit_trial
#print axioms adapt
end
end LimitPath
