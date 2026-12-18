import BraidMain
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
open intervalIntegral
variable {a b c d s x y : ℝ} {m : D}

structure Net (m : D) : Prop where
  ps : Pseudo m
  walk : ∀ x y,m x y≤base x y

theorem Net.reg (n : Net m) : Regular m := by
  constructor
  · intro x y z
    linarith only [n.ps.tri x z y,show m z y≤|z-y| from n.walk z y,abs_sub_comm y z]
  · intro x y z
    linarith only [n.ps.tri y z x,show m y z≤|y-z| from n.walk y z]

theorem Net.asc (n : Net m) (o : a≤b) : m a b≤b-a := by
  have h:=n.walk a b
  rwa [base,abs_of_nonpos (by linarith : a-b≤0),neg_sub] at h

theorem Net.desc (n : Net m) (o : a≤b) : m b a≤b-a := by
  rw [n.ps.sym];exact n.asc o

theorem iv_dom {f g : ℝ→ℝ} (l : a≤b) (u : Continuous f) (v : Continuous g)
    (h : ∀ z, a≤z → z≤b → f z≤g z) : iv a b f≤ iv a b g :=
  intervalIntegral.integral_mono_on l (u.intervalIntegrable _ _) (v.intervalIntegrable _ _)
    (fun z i=>h z i.1 i.2)

def tent (L A B : ℝ) := L^2/4+L*(A+B)/2-(A-B)^2/4

theorem Net.tent_bound {A B : ℝ} (n : Net m) (u : m x a≤A) (v : m x b≤B)
    (j : A-B≤b-a) (k : B-A≤b-a) : iv a b (m x) ≤ tent (b-a) A B := by
  let t:=(a+b+B-A)/2
  have l : a≤t :=by unfold t;linarith
  have r : t≤b :=by unfold t;linarith
  have e:=(n.reg.row x).cont
  have f : iv a t (m x) ≤ iv a t (fun y=>1*y+(A-a)) := by
    apply iv_dom l e (by fun_prop)
    intro y hy _
    linarith only [n.ps.tri x a y,u,n.asc hy]
  have g : iv t b (m x) ≤ iv t b (fun y=>(-1)*y+(B+b)) := by
    apply iv_dom r e (by fun_prop)
    intro y _ hy
    linarith only [n.ps.tri x b y,v,n.desc hy]
  rw [iv_add e a t]
  apply (add_le_add f g).trans_eq
  rw [affine_iv,affine_iv]
  unfold tent t;ring

def panel (m : D) (a b x : ℝ) := iv a b (m x)
def tile (m : D) (a b c d : ℝ) := iv a b (panel m c d)
theorem Net.panel_cont (n : Net m) (l : a≤b) (h : b-a≤1) : Continuous (panel m a b) := by
  apply Sm.cont
  intro x y
  have e:=(n.reg.row y).cont
  have w : iv a b (m x) ≤ iv a b (fun z=>m y z+|x-y|) :=
    iv_dom l (n.reg.row x).cont (e.add continuous_const) fun z _ _=>n.reg.col z x y
  unfold panel
  unfold iv at w ⊢
  rw [integral_add (e.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    integral_const,smul_eq_mul] at w
  linarith only [w,mul_le_mul_of_nonneg_right h (abs_nonneg (x-y))]

theorem iv_quad {f : ℝ→ℝ} (hf : Continuous f) (l : a≤b) (z A B C : ℝ)
    (e : ∀ t,a≤t → t≤b → f t ≤ A*(t-z)^2+B*(t-z)+C) :
    iv a b f ≤ A*((b-z)^3-(a-z)^3)/3+B*((b-z)^2-(a-z)^2)/2+C*(b-a) := by
  have g : iv a b f ≤ iv a b (fun t=> A*t^2+((B-2*A*z)*t+(C-B*z+A*z^2))) := by
    apply iv_dom l hf (by fun_prop)
    intro t u v
    apply (e t u v).trans_eq;ring
  apply g.trans_eq
  unfold iv
  rw [integral_add (f:=fun t:ℝ=>A*t^2) (g:=fun t:ℝ=>(B-2*A*z)*t+(C-B*z+A*z^2))
    (Continuous.intervalIntegrable (by fun_prop) _ _) (Continuous.intervalIntegrable (by fun_prop) _ _),
    integral_const_mul,integral_pow]
  rw [← show iv a b (fun t=>(B-2*A*z)*t+(C-B*z+A*z^2)) =
      ∫ t in a..b, (B-2*A*z)*t+(C-B*z+A*z^2) from rfl,affine_iv]
  norm_num;ring

#print axioms Net.tent_bound
end
end LimitPath
