import Jet28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}

theorem inverse28 (a b c d : ℝ) :
    3*diag*sysA a b c d-m2*(sysB (sysA a b c d) b+
      sysB (sysA a b c d) c+sysB (sysA a b c d) d) = -a ∧
    ∀ f : ℝ, diag*sysB (sysA a b c d) f-m2*sysA a b c d= -f := by
  have l (s f : ℝ) : diag*sysB s f=m2*s-f:=by
    unfold sysB
    field_simp [diag_pos.ne']
  refine ⟨?_,fun f=>by rw [l];ring⟩
  have m : sysA a b c d*(3*(diag^2-m2^2))= -(diag*a+m2*(b+c+d)) :=
    div_mul_cancel₀ _ det_pos.ne'
  apply mul_left_cancel₀ diag_pos.ne'
  have t (f : ℝ) := congrArg (fun q=>m2*q) (l (sysA a b c d) f)
  simp only at t
  linarith only [m,t b,t c,t d]

def Hess28 (r : Output4) : Output4 :=
  (3*diag*r.1-m2*(r.2.1+r.2.2.1+r.2.2.2),diag*r.2.1-m2*r.1,
    diag*r.2.2.1-m2*r.1,diag*r.2.2.2-m2*r.1)

theorem residual28 (b : Input5) :
    Hess28 (predicted b)=(-apply5 hA b,-apply5 hX b,-apply5 hY b,-apply5 hZ b) := by
  have t:=inverse28 (apply5 hA b) (apply5 hX b) (apply5 hY b) (apply5 hZ b)
  exact Prod.ext t.1 (Prod.ext (t.2 _) (Prod.ext (t.2 _) (t.2 _)))

def gradient28 (p : ℝ) (v : Output4) : Output4 :=
  (ga p v.1 v.2.1 v.2.2.1 v.2.2.2,gx p v.1 v.2.1 v.2.2.1 v.2.2.2,
    gy p v.1 v.2.1 v.2.2.1 v.2.2.2,gz p v.1 v.2.1 v.2.2.1 v.2.2.2)

def position28 (p : ℝ) (v : Output4) : Output4 :=
  (A+p*(p*v.1),B+p*(-V+p*v.2.1),B+p*(p*v.2.2.1),B+p*(V+p*v.2.2.2))

theorem gradient_id28 (p : ℝ) (v : Output4) :
    gradient28 p (position28 p v)=p^2 • (Hess28 v-Hess28 (map28 p v)) := by
  rcases v with ⟨a,x,y,z⟩
  rw [map28,residual28]
  simp only [gradient28,position28,Hess28,apply5,lift28,ga,gx,gy,gz,gl_long,gr_long,gl_short,gr_short,
    Prod.mk_sub_mk,Prod.smul_mk,Prod.mk.injEq,smul_eq_mul]
  have e:=congrArg (fun r=>p*r) diag_v
  dsimp only at e
  unfold hA hX hY hZ mL mR
  refine ⟨?_,?_,?_,?_⟩ <;> linarith only [e]

theorem position_hess28 (p : ℝ) (v : Output4) :
    Hess28 (position28 p v)=Hess28 (position28 p 0)+p^2 • Hess28 v := by
  simp only [Hess28,position28,Prod.smul_mk,Prod.mk_add_mk,Prod.mk.injEq,Prod.fst_zero,
    Prod.snd_zero,smul_eq_mul]
  refine ⟨?_,?_,?_,?_⟩ <;> ring

theorem frozen28 (p : ℝ) (v : Output4) :
    Hess28 (position28 p (map28 p v))=
    Hess28 (position28 p v)-gradient28 p (position28 p v) := by
  rw [gradient_id28,position_hess28 p (map28 p v),position_hess28 p v,smul_sub]
  abel

#print axioms frozen28
#print axioms gradient_id28
end
end LimitPath
