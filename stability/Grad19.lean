import Localize19
set_option autoImplicit false
set_option maxHeartbeats 36000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
variable {a b c d s t p : ℝ}

open Filter Topology
theorem zeroSlope19 {f : ℝ→ℝ} (A B C : ℝ)
 (h : ∀ u, f u = f 0 + A*u+B*u^2+C*u^3) (m : IsLocalMin f 0) : A=0 := by
 have v:=hasDerivAt_id' (0:ℝ)
 have e : HasDerivAt f A 0 := by
   have z:=(((v.const_mul A).const_add (f 0)).add ((v.pow 2).const_mul B)).add ((v.pow 3).const_mul C)
   convert z using 1
   · funext u
     exact h u
   · norm_num
 exact m.hasDerivAt_eq_zero e

def grad019 (a b c d p : ℝ) := (9*a^2*p^2 - 4*a^2*p - 10*a^2 - 18*a*b*p^2 + 12*a*b*p + 6*a*c*p - 6*a*c - 16*a*d*p^2 + 22*a*d*p - 6*a*d + 20*a*p^2 - 32*a*p + 24*a + 9*b^2*p^2 - 6*b^2*p + 2*b*c*p^2 - 2*b*c*p + 6*b*d*p^2 - 6*b*d*p - 12*b*p^2 + 8*b*p - 2*c^2*p^2 - c^2*p + 3*c^2 + 2*c*d*p^2 - 2*c*d*p + 4*c*p - 4*c - 3*d^2*p + 3*d^2 + 4*d*p - 4*d)/4
theorem station019 (hp : prob16 p) (g : region19 a b c d)
 (opt : Best (braid a b c d) p) : grad019 a b c d p=0 := by
 let f := fun w : ℝ => q19 p (a+w) b c d
 have h : IsLocalMin f 0 := by
   have gg : ∀ᶠ w : ℝ in 𝓝 0, |w| < 1/1000 := by
     simpa only [Real.dist_eq,sub_zero,Metric.mem_ball] using
       (show ∀ᶠ w : ℝ in 𝓝 0, w ∈ Metric.ball (0:ℝ) (1/1000) from Metric.ball_mem_nhds _ (by norm_num))
   filter_upwards [gg] with w hw
   have r : shortLeft (a+w) b c d := by
     simp only [region19,near19,abs_le] at g
     rw [abs_lt] at hw
     unfold shortLeft Ordered4
     repeat' first | constructor | linarith only [hw,g]
   have t:=opt.2 _ (skew_bound r (p:=0) le_rfl zero_le_one).1
   rw [formula19 (order19 g),formula19 r] at t
   simp only [f,add_zero]
   exact le_of_mul_le_mul_left (le_of_add_le_add_left t) (show 0<p by linarith [hp.1])
 apply zeroSlope19 (f:=f) _ ((9*a*p^2 - 4*a*p - 10*a - 9*b*p^2 + 6*b*p + 3*c*p - 3*c - 8*d*p^2 + 11*d*p - 3*d + 10*p^2 - 16*p + 12)/4) ((9*p^2 - 4*p - 10)/12) _ h
 intro w
 unfold f grad019 q19 mix19 lineS twoPart16 lineU part gain tollIn
 ring

def grad119 (a b c d p : ℝ) := (-9*a^2*p^2 + 6*a^2*p + 18*a*b*p^2 - 12*a*b*p + 2*a*c*p^2 - 2*a*c*p + 6*a*d*p^2 - 6*a*d*p - 12*a*p^2 + 8*a*p - 14*b^2*p^2 + 19*b^2*p - 5*b^2 - 4*b*c*p^2 - 2*b*c*p - 2*b*d*p^2 + 8*b*d*p - 6*b*d + 16*b*p^2 - 20*b*p + 12*b + 2*c^2*p^2 + c^2*p - 2*c*d*p^2 + 2*c*d*p - 4*c*p + 3*d^2*p^2 - 6*d^2*p + 3*d^2 - 4*d*p^2 + 8*d*p - 4*d)/4
theorem station119 (hp : prob16 p) (g : region19 a b c d)
 (opt : Best (braid a b c d) p) : grad119 a b c d p=0 := by
 let f := fun w : ℝ => q19 p a (b+w) c d
 have h : IsLocalMin f 0 := by
   have gg : ∀ᶠ w : ℝ in 𝓝 0, |w| < 1/1000 := by
     simpa only [Real.dist_eq,sub_zero,Metric.mem_ball] using
       (show ∀ᶠ w : ℝ in 𝓝 0, w ∈ Metric.ball (0:ℝ) (1/1000) from Metric.ball_mem_nhds _ (by norm_num))
   filter_upwards [gg] with w hw
   have r : shortLeft a (b+w) c d := by
     simp only [region19,near19,abs_le] at g
     rw [abs_lt] at hw
     unfold shortLeft Ordered4
     repeat' first | constructor | linarith only [hw,g]
   have t:=opt.2 _ (skew_bound r (p:=0) le_rfl zero_le_one).1
   rw [formula19 (order19 g),formula19 r] at t
   simp only [f,add_zero]
   exact le_of_mul_le_mul_left (le_of_add_le_add_left t) (show 0<p by linarith [hp.1])
 apply zeroSlope19 (f:=f) _ ((9*a*p^2 - 6*a*p - 14*b*p^2 + 19*b*p - 5*b - 2*c*p^2 - c*p - d*p^2 + 4*d*p - 3*d + 8*p^2 - 10*p + 6)/4) ((-14*p^2 + 19*p - 5)/12) _ h
 intro w
 unfold f grad119 q19 mix19 lineS twoPart16 lineU part gain tollIn
 ring

def grad219 (a b c d p : ℝ) := (3*a^2*p - 3*a^2 + 2*a*b*p^2 - 2*a*b*p - 4*a*c*p^2 - 2*a*c*p + 6*a*c + 2*a*d*p^2 - 2*a*d*p + 4*a*p - 4*a - 2*b^2*p^2 - b^2*p + 4*b*c*p^2 + 2*b*c*p - 2*b*d*p^2 + 2*b*d*p - 4*b*p + 5*c^2*p^2 - 10*c^2*p + 5*c^2 + 6*c*d*p^2 - 12*c*d*p - 12*c*p^2 + 24*c*p - 4*c - 3*d^2*p^2 + 6*d^2*p + 4*d*p^2 - 8*d*p)/4
theorem station219 (hp : prob16 p) (g : region19 a b c d)
 (opt : Best (braid a b c d) p) : grad219 a b c d p=0 := by
 let f := fun w : ℝ => q19 p a b (c+w) d
 have h : IsLocalMin f 0 := by
   have gg : ∀ᶠ w : ℝ in 𝓝 0, |w| < 1/1000 := by
     simpa only [Real.dist_eq,sub_zero,Metric.mem_ball] using
       (show ∀ᶠ w : ℝ in 𝓝 0, w ∈ Metric.ball (0:ℝ) (1/1000) from Metric.ball_mem_nhds _ (by norm_num))
   filter_upwards [gg] with w hw
   have r : shortLeft a b (c+w) d := by
     simp only [region19,near19,abs_le] at g
     rw [abs_lt] at hw
     unfold shortLeft Ordered4
     repeat' first | constructor | linarith only [hw,g]
   have t:=opt.2 _ (skew_bound r (p:=0) le_rfl zero_le_one).1
   rw [formula19 (order19 g),formula19 r] at t
   simp only [f,add_zero]
   exact le_of_mul_le_mul_left (le_of_add_le_add_left t) (show 0<p by linarith [hp.1])
 apply zeroSlope19 (f:=f) _ ((-2*a*p^2 - a*p + 3*a + 2*b*p^2 + b*p + 5*c*p^2 - 10*c*p + 5*c + 3*d*p^2 - 6*d*p - 6*p^2 + 12*p - 2)/4) ((5*p^2 - 10*p + 5)/12) _ h
 intro w
 unfold f grad219 q19 mix19 lineS twoPart16 lineU part gain tollIn
 ring

def grad319 (a b c d p : ℝ) := (-8*a^2*p^2 + 11*a^2*p - 3*a^2 + 6*a*b*p^2 - 6*a*b*p + 2*a*c*p^2 - 2*a*c*p - 6*a*d*p + 6*a*d + 4*a*p - 4*a - b^2*p^2 + 4*b^2*p - 3*b^2 - 2*b*c*p^2 + 2*b*c*p + 6*b*d*p^2 - 12*b*d*p + 6*b*d - 4*b*p^2 + 8*b*p - 4*b + 3*c^2*p^2 - 6*c^2*p - 6*c*d*p^2 + 12*c*d*p + 4*c*p^2 - 8*c*p - 5*d^2*p + 10*d^2 + 4*d*p - 8*d)/4
theorem station319 (hp : prob16 p) (g : region19 a b c d)
 (opt : Best (braid a b c d) p) : grad319 a b c d p=0 := by
 let f := fun w : ℝ => q19 p a b c (d+w)
 have h : IsLocalMin f 0 := by
   have gg : ∀ᶠ w : ℝ in 𝓝 0, |w| < 1/1000 := by
     simpa only [Real.dist_eq,sub_zero,Metric.mem_ball] using
       (show ∀ᶠ w : ℝ in 𝓝 0, w ∈ Metric.ball (0:ℝ) (1/1000) from Metric.ball_mem_nhds _ (by norm_num))
   filter_upwards [gg] with w hw
   have r : shortLeft a b c (d+w) := by
     simp only [region19,near19,abs_le] at g
     rw [abs_lt] at hw
     unfold shortLeft Ordered4
     repeat' first | constructor | linarith only [hw,g]
   have t:=opt.2 _ (skew_bound r (p:=0) le_rfl zero_le_one).1
   rw [formula19 (order19 g),formula19 r] at t
   simp only [f,add_zero]
   exact le_of_mul_le_mul_left (le_of_add_le_add_left t) (show 0<p by linarith [hp.1])
 apply zeroSlope19 (f:=f) _ ((-3*a*p + 3*a + 3*b*p^2 - 6*b*p + 3*b - 3*c*p^2 + 6*c*p - 5*d*p + 10*d + 2*p - 4)/4) ((10 - 5*p)/12) _ h
 intro w
 unfold f grad319 q19 mix19 lineS twoPart16 lineU part gain tollIn
 ring

end
end LimitPath
