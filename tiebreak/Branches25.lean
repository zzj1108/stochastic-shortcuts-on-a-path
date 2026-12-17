import Class25
import Coefficient25
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Bool}
open Filter Topology


def coeff25 (t : ℝ) := R25 0 0 (-(t*V/2)) (t*V)
def trial25 (p t : ℝ) := layout25 p 0 (-(t*V/2)) (t*V)

theorem choice25 : coeff25 1=short25 ∧ coeff25 (-1)=long25 ∧ short25<10 := by
  refine ⟨?_,?_,?_⟩
  · simpa only [coeff25,one_mul,neg_div] using short_coeff25
  · simpa only [coeff25,neg_one_mul,neg_div,neg_neg] using long_coeff25
  · have h1 : V^2≤1:=by nlinarith [param.2.2.2.2]
    unfold short25
    exact lt_of_le_of_lt (mul_le_of_le_one_right (by linarith [tau_bounds]) h1)
      (by linarith [tau_bounds])

theorem price25 (hp : SmallP p) (g : layout25 p a x y∈box 3)
    (q0 : t=1 ∨ t= -1) (e : |x-y|=t*(y-x)) :
    norm25 (layout25 p a x y) p=E25 a x y t/p+R25 p a x y := by
  have m:=full25 (a:=a) (x:=x) (y:=y) hp.1.le (valid_of_mem g 0) (valid_of_mem g 2)
  rw [exact25 q0 e] at m
  rw [norm25,base25]
  field_simp [hp.1.ne']
  have j:=congrArg (fun z=>z*p) m
  dsimp only at j
  linarith only [j]

theorem lower_branch25 (he : 0<r) (q0 : t=1 ∨ t= -1) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, ∀ a x y, layout25 p a x y∈box 3 →
    |x-y|=t*(y-x) → coeff25 t-r<norm25 (layout25 p a x y) p := by
  filter_upwards [uniform25 he t,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/1000 by norm_num))] with p k0 h1 h2
  intro a x y g e
  have hp : SmallP p:=⟨h1,le_of_lt h2⟩
  by_cases v0 : norm25 (layout25 p a x y) p≤10
  · have f:=abs_lt.mp (k0 a x y (bound25 hp g v0 q0 e))
    have h3 : 0≤E25 a x y t:=by
      linarith only [dist25 a x y t,sq_nonneg a,sq_nonneg (x+t*V/2),sq_nonneg (y-t*V)]
    rw [price25 hp g q0 e,coeff25]
    linarith only [f,div_nonneg h3 hp.1.le]
  · rcases q0 with rfl|rfl <;> linarith only [v0,he,choice25,signs25]

theorem trial_valid25 (hp : SmallP p) (q0 : t=1 ∨ t= -1) :
    trial25 p t∈Cap24 0 ∧ norm25 (trial25 p t) p=R25 p 0 (-(t*V/2)) (t*V) := by
  have b:=mul_le_of_le_one_left hp.1.le param.2.2.2.2.2
  have c:=mul_pos param.2.2.2.2.1 hp.1
  have g : trial25 p t∈Cap24 0 := by
    rw [trial25,layout25,mul_zero,add_zero]
    apply cap25
    · apply (arm_ok hp _).1
      rcases q0 with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [b,c]
    · apply (arm_ok hp _).1
      rcases q0 with rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith only [b,c]
  have d : |-(t*V/2)-t*V|=t*(t*V- -(t*V/2)) := by
    rcases q0 with rfl|rfl
    · rw [abs_of_nonpos (by linarith [param.2.2.2.2.1])];ring
    · rw [abs_of_nonneg (by linarith [param.2.2.2.2.1])];ring
  refine ⟨g,?_⟩
  rw [trial25,price25 hp g.1 q0 d]
  simp [E25,L25]

theorem trials25 (he : 0<r) (q0 : t=1 ∨ t= -1) :
    ∀ᶠ p : ℝ in 𝓝[>] 0, trial25 p t∈Cap24 0 ∧ |norm25 (trial25 p t) p-coeff25 t|<r := by
  filter_upwards [uniform25 he t,self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
    (gt_mem_nhds (show (0:ℝ)<1/1000 by norm_num))] with p k0 h1 h2
  have hp : SmallP p:=⟨h1,le_of_lt h2⟩
  obtain ⟨g,w0⟩:=trial_valid25 hp q0
  refine ⟨g,?_⟩
  rw [w0]
  apply k0
  simp [E25,L25,hp.1.le]

#print axioms lower_branch25
#print axioms trials25
end
end LimitPath
