import Shift28
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology
variable {a x y z p c : ℝ}


def nu28 : ℝ := (-238712377+125267168*Real.sqrt 2)/2470629

def linear28 (b f g : ℝ) :=
  -3*V*b/2-5*V*g/2-b*m2-diag*f+2*diag*g+3*f-4*g*τ-3*g

def tail28 (p a x y z : ℝ) :=
  (-9*V^2/4 + 3*V*a - 3*V*x/2 - 9*V*y/2 + 3*V*z + a*m2 + 3*a*y/2 - 3*a*z/2 - diag*z - x + 5*y^2/4 - 5*z^2/4 + 2*z*τ + z)+
  p*(-3*V*a/2 + 3*V*x - 3*V*z/2 - 3*a^2/4 - 3*a*y/2 + 3*a*z + 3*x*y/2 - 3*x*z/2 - y^2/2 - 3*y*z + 3*z^2/4)+
  p^2*(3*a^2/4 - 3*a*z/2 - 3*x^2/4 + 3*x*z/2)

def value28 (b : ℝ × Output4) : ℝ :=
  let w:=shift28 b.1 b.2
  (linear28 w.1 w.2.2.1 w.2.2.2+tail28 b.1 b.2.1 b.2.2.1 b.2.2.2.1 b.2.2.2.2)/diag

theorem cont_value28 : Continuous value28 := by
  have h:=shift_cont28
  unfold value28 linear28 tail28
  fun_prop

theorem nu_eq28 : value28 (0,first28)=nu28 := by
  simp only [value28,shift_zero28]
  simp only [next28,first28]
  rw [div_eq_iff diag_pos.ne']
  simp only [linear28,tail28,dA28,dY28,dZ28,ca,cx,cy,cz,diag,V,m2,τ,nu28,zero_mul,add_zero,
    zero_pow,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true]
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem nu_neg28 : -25<nu28 ∧ nu28< -24 := by
  have f:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have g:=Real.sqrt_nonneg 2
  have h : 14142/10000<Real.sqrt 2:=by nlinarith
  have k : Real.sqrt 2<14143/10000:=by nlinarith
  unfold nu28
  constructor <;> linarith

theorem linear_step28 (p : ℝ) (v w : Output4) (e : v=first28 + p • w) :
    num27 p v.1 v.2.1 v.2.2.1 v.2.2.2 = num27 0 ca cx cy cz+
      p*(linear28 w.1 w.2.2.1 w.2.2.2+tail28 p v.1 v.2.1 v.2.2.1 v.2.2.2) := by
  have l:=congrArg Prod.fst e
  have m:=congrArg (fun z : Output4=>z.2.2.1) e
  have n:=congrArg (fun z : Output4=>z.2.2.2) e
  change v.1=ca+p*w.1 at l
  change v.2.2.1=cy+p*w.2.2.1 at m
  change v.2.2.2=cz+p*w.2.2.2 at n
  unfold num27 linear28 tail28
  rw [l,m,n]
  ring

theorem quotient28 (hp : Tiny p) (h0 : Canonical p a x y z) :
    (z-y-V*p-lambda26*p^2-mu27*p^3)/p^4=value28 (p,output4 p a x y z) := by
  let v:=output4 p a x y z
  have e : (z-y-V*p-lambda26*p^2)/p^3=num27 p v.1 v.2.1 v.2.2.1 v.2.2.2/diag:=quotient27 hp h0
  rw [linear_step28 p v _ (exact_shift28 hp h0),add_div,at_zero27,mul_div_assoc] at e
  change _=mu27+p*value28 (p,v) at e
  change _=value28 (p,v)
  rw [div_eq_iff (pow_pos hp.1 3).ne'] at e
  rw [div_eq_iff (pow_pos hp.1 4).ne']
  linarith only [e]

theorem fourth28 {p a x y z : ℕ→ℝ} (h : ∀ i, Tiny (p i)) (l : Tendsto p atTop (𝓝 0))
    (o : ∀ i, Canonical (p i) (a i) (x i) (y i) (z i)) :
    Tendsto (fun i=>(z i-y i-V*p i-lambda26*(p i)^2-mu27*(p i)^3)/(p i)^4) atTop (𝓝 nu28) := by
  have t0:=l.prodMk_nhds (second_limits h l o)
  rw [←nu_eq28]
  apply (cont_value28.continuousAt.tendsto.comp t0).congr'
  exact Eventually.of_forall fun i=>(quotient28 (h i) (o i)).symm

#print axioms nu_eq28
#print axioms nu_neg28
#print axioms fourth28
end
end LimitPath
