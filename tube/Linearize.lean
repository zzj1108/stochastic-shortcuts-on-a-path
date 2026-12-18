import Gradient
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {p u v w t : ℝ}
def diag := 1 + τ/2
def tipC := (1-τ^2)/2
def mL (u v : ℝ) := diag*u-m2*v
def mR (u v : ℝ) := diag*v-m2*u
def qL (u v : ℝ) := -2*u^2+3*(v-u)^2/4
def qR (u v : ℝ) := 2*v^2-3*(v-u)^2/4
def sL (p u v : ℝ) := (1-2*τ)*u-v+p*qL u v
def sR (p u v : ℝ) := (1+2*τ)*v-u+p*qR u v

theorem gl_long (p u v : ℝ) : gl (A+p*u) (B+p*v)=p*mL u v+p^2*qL u v := by
  unfold gl A B mL diag m2 qL
  linarith only [tau_eq]
theorem gr_long (p u v : ℝ) : gr (A+p*u) (B+p*v)=p*mR u v+p^2*qR u v := by
  unfold gr A B mR diag m2 qR
  linarith only [tau_eq]
theorem gl_short (p u v : ℝ) : gl (B+p*u) (B+p*v)=tipC+p*sL p u v := by
  unfold gl B tipC sL qL;ring
theorem gr_short (p u v : ℝ) : gr (B+p*u) (B+p*v)= -tipC+p*sR p u v := by
  unfold gr B tipC sR qR;ring

def hA (p u v w t : ℝ) := qL u v+(1-p)*qL u w+(1-p)^2*qL u t-mL u w-(2-p)*mL u t
def hX (p u v w t : ℝ) := qR u v+sL p v w+(1-p)*sL p v t-tipC
def hY (p u v w t : ℝ) := (1-p)*qR u w-mR u w+sR p v w+sL p w t
def hZ (p u v w t : ℝ) := (1-p)^2*qR u t-(2-p)*mR u t+(1-p)*sR p v t+sR p w t+tipC

theorem diag_v : diag*V=2*tipC := by
  unfold diag V tipC;linarith only [tau_eq]

theorem lin_crit (hp : 0<p) (o : Critical p (A+p*u) (B+p*v) (B+p*w) (B+p*t)) :
    3*diag*u-m2*(v+w+t)+p*hA p u v w t=0 ∧
    diag*(v+V)-m2*u+p*hX p u v w t=0 ∧
    diag*w-m2*u+p*hY p u v w t=0 ∧
    diag*(t-V)-m2*u+p*hZ p u v w t=0 := by
  obtain ⟨a,b,c,d⟩:=o
  unfold ga at a;unfold gx at b;unfold gy at c;unfold gz at d
  rw [gl_long,gl_long,gl_long] at a
  rw [gr_long,gl_short,gl_short] at b
  rw [gr_long,gr_short,gl_short] at c
  rw [gr_long,gr_short,gr_short] at d
  have e:=congrArg (fun r=>p*r) diag_v
  dsimp only at e
  simp only [mL,mR] at a b c d
  unfold hA hX hY hZ mL mR
  refine ⟨?_,?_,?_,?_⟩ <;> apply mul_left_cancel₀ hp.ne'
  · linarith only [a]
  · linarith only [b,e]
  · linarith only [c]
  · linarith only [d,e]

def sysA (a b c d : ℝ) := -(diag*a+m2*(b+c+d))/(3*(diag^2-m2^2))
def sysB (s b : ℝ) := (m2*s-b)/diag

theorem diag_pos : 0<diag := by unfold diag;linarith [tau_bounds]
theorem det_pos : 0<3*(diag^2-m2^2) := by
  rw [sq_sub_sq]
  have a : 0<diag+m2 := by unfold diag m2;linarith [tau_bounds]
  have b : 0<diag-m2 := by unfold diag m2;linarith [tau_bounds]
  positivity

theorem solve_star {a b c d : ℝ}
    (h : 3*diag*u-m2*(v+w+t)+a=0)
    (i : diag*v-m2*u+b=0) (j : diag*w-m2*u+c=0) (k : diag*t-m2*u+d=0) :
    u=sysA a b c d ∧ v=sysB u b ∧ w=sysB u c ∧ t=sysB u d := by
  unfold sysA sysB
  refine ⟨(eq_div_iff det_pos.ne').mpr ?_,(eq_div_iff diag_pos.ne').mpr ?_,
    (eq_div_iff diag_pos.ne').mpr ?_,(eq_div_iff diag_pos.ne').mpr ?_⟩
  · have q:=congrArg (fun r=>diag*r) h
    have l:=congrArg (fun r=>m2*r) (show diag*(v+w+t)-3*m2*u+(b+c+d)=0 by linarith only [i,j,k])
    dsimp only at q l
    linarith only [q,l]
  · linarith only [i]
  · linarith only [j]
  · linarith only [k]

def correction (p u v w t : ℝ) := sysA (hA p u v w t) (hX p u v w t) (hY p u v w t) (hZ p u v w t)

theorem second_identity (hp : 0<p) (o : Critical p (A+p*u) (B+p*v) (B+p*w) (B+p*t)) :
    u/p=correction p u v w t ∧
    (v+V)/p=sysB (u/p) (hX p u v w t) ∧
    w/p=sysB (u/p) (hY p u v w t) ∧
    (t-V)/p=sysB (u/p) (hZ p u v w t) := by
  obtain ⟨a,b,c,d⟩:=lin_crit hp o
  apply solve_star (a:=hA p u v w t) (b:=hX p u v w t) (c:=hY p u v w t) (d:=hZ p u v w t)
  all_goals field_simp [hp.ne']
  · linarith only [a]
  · linarith only [b]
  · linarith only [c]
  · linarith only [d]
#print axioms lin_crit
#print axioms second_identity
end
end LimitPath
