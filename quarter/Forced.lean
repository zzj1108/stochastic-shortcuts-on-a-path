import Adaptive
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p : ℝ} {u : Trio}

theorem strong_errors (hp : Narrow p) (o : Best u p) (n : NearLeft u) :
    err (V*p) (spanV u)≤(36*p/10000)^2 ∧ err (V*p) (midV u)≤(36*p/10000)^2 ∧
    50*fees u≤2*p/10000 := by
  have g:=hp.1
  have f : fitRadius u p≤36*p/10000 := by
    linarith only [adapt hp o n,mul_le_mul_of_nonneg_right hp.2 g.le]
  have w : fitRadius u p^2≤(36*p/10000)^2 :=
    pow_le_pow_left₀ (Real.sqrt_nonneg _) f 2
  obtain ⟨a,b,c⟩:=from_radius g u
  refine ⟨a.trans w,b.trans w,?_⟩
  apply le_of_mul_le_mul_left _ g
  linarith only [c,w,sq_nonneg p]

theorem Narrow.rise {a b : Vec3} {d : ℝ} (hp : Narrow p) (hd : 0≤d) (l : d≤2*p/10000)
    (w : err (V*p) a≤(36*p/10000)^2)
    (s : ∀ i,|a i-b i|≤d) : err (V*p) b≤err (V*p) a+23*p*d/1000 := by
  have m:=mul_nonneg param.2.2.2.2.1.le hp.1.le
  have q:=hp.1
  linarith only [err_move m hd (by positivity) w s,mul_le_mul_of_nonneg_right l hd,mul_nonneg q.le hd]

theorem strong_zero (hp : Narrow p) (o : Best u p) (n : NearLeft u) : fees u=0 := by
  obtain ⟨v,c,h⟩:=flatten u
  obtain ⟨a,b,l⟩:=strong_errors hp o n
  have m:=hp.1
  have r : CloseTo v p := by
    apply close_mem hp.small
    intro i
    have t:=delta_tri (v i) (u i) anchor
    rw [delta_sym (v i) (u i)] at t
    change radius (v i) ≤ delta (u i) (v i)+radius (u i) at t
    have k:=mul_nonneg param.2.2.2.2.1.le m.le
    have q : 0≤36*p/10000:=by positivity
    have z : radius (u i)≤V*p+36*p/10000:=by
      rw [rad_eq];exact max_le (err_sup _ k q a i) (err_sup _ k q b i)
    linarith only [t,h i,l,z,m,mul_le_mul_of_nonneg_right param.2.2.2.2.2 m.le]
  have t:=compare_excess hp.small (hp.loc o) r h o
  have ab : aa+bb≤2/3:=by unfold aa bb;linarith [tau_bounds]
  rw [decompose,decompose,common_fees c] at t
  have f:=fees_nn u
  have q : 0≤50*fees u:=by positivity
  have x:=hp.rise (a:=spanV u) (b:=spanV v) q l a
    (fun i=> (coordinates _ _).1.trans (h i))
  have y:=hp.rise (a:=midV u) (b:=midV v) q l b
    (fun i=> (coordinates _ _).2.trans (h i))
  have j : 0≤aa := by linarith [param.1]
  have k : 0≤bb := by linarith [param.2.2.1]
  have g : 0≤p^2*fees u := by positivity
  apply le_antisymm _ f
  apply le_of_mul_le_mul_left _ (by positivity : 0<p^2)
  linarith only [t,mul_le_mul_of_nonneg_left x (mul_nonneg m.le j),
    mul_le_mul_of_nonneg_left y (mul_nonneg m.le k),
    mul_le_mul_of_nonneg_right ab g,
    mul_le_mul_of_nonneg_right hp.2 g,g]

theorem left_forced (hp : Narrow p) (o : Best u p) (n : NearLeft u) :
    ∀ i,(u i).1=(u 0).1 := by
  intro i
  have t:=n i
  rw [strong_zero hp o n,mul_zero] at t
  exact sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm t (abs_nonneg _)))

theorem stable (hp : Narrow p) (o : Best u p) : Common u := by
  rcases orient u with h|h
  · exact Or.inl (left_forced hp o h)
  · right
    intro i
    have t:=left_forced hp (flip_best o) h i
    change 1-(u i).2=1-(u 0).2 at t
    linarith
#print axioms strong_errors
#print axioms strong_zero
#print axioms stable
end
end LimitPath
