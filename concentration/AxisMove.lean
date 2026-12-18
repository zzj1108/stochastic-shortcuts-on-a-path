import EnergyMove
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {h d p s x y : ℝ} {i j k : Fin 3} {a b : Vec3}

theorem perm3 (o : Order3 i j k) :
    (i=0 ∧ j=1 ∧ k=2) ∨ (i=0 ∧ j=2 ∧ k=1) ∨ (i=1 ∧ j=0 ∧ k=2) ∨
    (i=1 ∧ j=2 ∧ k=0) ∨ (i=2 ∧ j=0 ∧ k=1) ∨ (i=2 ∧ j=1 ∧ k=0) := by
  unfold Order3 at o;omega

theorem axis_perm (h : ℝ) (a : Vec3) (o : Order3 i j k) :
    err h a=axis h (a i) (a j) (a k) := by
  unfold err
  rcases perm3 o with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩
  · rfl
  · exact axis23 ..
  · exact axis12 ..
  · exact (axis12 ..).trans (axis23 ..)
  · exact (axis23 ..).trans (axis12 ..)
  · exact axis13 ..

theorem axis_upper (hh : 0≤h) (a : Vec3) (o : Order3 i j k) :
    err h a ≤ (a i+h)^2+(a j)^2+(a k-h)^2 := by
  rw [axis_perm h a o]
  have q : 2*(a k-a i)≤ |a i-a j|+|a i-a k|+|a j-a k| := by
    linarith only [neg_le_abs (a i-a j),neg_le_abs (a i-a k),neg_le_abs (a j-a k)]
  unfold axis
  linarith only [mul_le_mul_of_nonneg_left q hh]

theorem sq_inc (hd : 0≤d) (hs : 0≤s) (a : x^2≤s^2) (b : |x-y|≤d) :
    y^2 ≤ x^2+2*s*d+d^2 := by
  have t:=mul_le_mul (sq_to_abs hs a) b (abs_nonneg _) hs
  have z : (x-y)^2≤d^2 := by nlinarith only [b,hd,sq_abs (x-y),abs_nonneg (x-y)]
  rw [← abs_mul] at t
  linarith only [z,neg_le_abs (x*(x-y)),t]

theorem err_move (hh : 0≤h) (hd : 0≤d) (hs : 0≤s) (w : err h a≤s^2)
    (l : ∀ i,|a i-b i|≤d) : err h b≤err h a+3*(2*s*d+d^2) := by
  obtain ⟨i,j,k,o,_,_,t⟩:=sort_error h a
  rw [t] at w ⊢
  have x:=sq_inc (x:=a i+h) (y:=b i+h) hd hs
    (by linarith only [w,sq_nonneg (a j),sq_nonneg (a k-h)]) (by simpa using l i)
  have y:=sq_inc hd hs (by linarith only [w,sq_nonneg (a i+h),sq_nonneg (a k-h)]) (l j)
  have z:=sq_inc (x:=a k-h) (y:=b k-h) hd hs
    (by linarith only [w,sq_nonneg (a j),sq_nonneg (a i+h)]) (by simpa using l k)
  linarith only [x,y,z,axis_upper hh b o]

def Tiny (p : ℝ) := 0<p ∧ p≤1/10000000000000000
theorem Tiny.small (hp : Tiny p) : SmallP p := ⟨hp.1,by linarith [hp.2]⟩
theorem Tiny.sigma_bound (hp : Tiny p) : sigma p≤p/10000 := by
  have q:=hp.1
  have t:=mul_le_mul_of_nonneg_right hp.2 (sq_nonneg p)
  nlinarith only [t,sigma_sq q.le,q,sigma_nonneg p]

theorem Tiny.fee_bound (hp : Tiny p) {u : Trio} (o : Best u p) :
    50*fees u≤p/10000 := by
  linarith only [(opt_errors hp.small o).2.2,mul_le_mul_of_nonneg_right hp.2 hp.1.le,hp.1]

theorem Tiny.radius_bound (hp : Tiny p) {u : Trio} (o : Best u p) (i : Fin 3) :
    radius (u i) ≤ 2*p := by
  linarith only [(optimum_axes hp.small o).1 i,hp.sigma_bound,
    mul_le_mul_of_nonneg_right param.2.2.2.2.2 hp.1.le,hp.1]

theorem Tiny.loc (hp : Tiny p) {u : Trio} (o : Best u p) : CloseTo u p :=
  ⟨o.1,fun i=>by linarith only [hp.radius_bound o i,hp.1]⟩

theorem Tiny.rise (hp : Tiny p) (hd : 0≤d) (g : d≤p/10000) (w : err (V*p) a≤32000000*p^3)
    (l : ∀ i,|a i-b i|≤d) : err (V*p) b≤err (V*p) a+p*d/1000 := by
  have m:=mul_nonneg param.2.2.2.2.1.le hp.1.le
  rw [← sigma_sq hp.1.le] at w
  linarith only [err_move m hd (sigma_nonneg p) w l,mul_le_mul_of_nonneg_right hp.sigma_bound hd,
    mul_le_mul_of_nonneg_right g hd,mul_nonneg hp.1.le hd]
#print axioms err_move
end
end LimitPath
