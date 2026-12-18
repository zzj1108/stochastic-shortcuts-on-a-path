import Polynomial26
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}
variable {h q s d : ℝ} {i j k : Fin 3}
variable {w : Vec3} {l m : Fin 3}
open Filter Topology


theorem rest_bound26 (hp : SmallP p) (l : |x|≤1) (m : |y|≤1) (n : |z|≤1) :
    |rest26 p x y z|≤32 := by
  have s0 (x : ℝ) (a0 : |x|≤1) : x^2≤1:=by nlinarith [abs_le.mp a0]
  have w0 (x : ℝ) (a0 : |x|≤1) : |x^3|≤1:=by
    rw [←pow_abs];exact pow_le_one₀ (abs_nonneg _) a0
  have g (x : ℝ) (a0 : |x|≤1) : |D25 0 x|≤1 := by
    have q:=abs_le.mp (w0 x a0)
    unfold D25
    rw [abs_le]
    constructor <;> linarith only [q]
  have j (x y : ℝ) (a : |x|≤1) (b : |y|≤1) : |J26 x y|≤4 := by
    have e : |(y-x)^3|≤8:=by
      rw [←pow_abs]
      exact (pow_le_pow_left₀ (abs_nonneg _) (show |y-x|≤2 by linarith [abs_sub y x]) 3).trans (by norm_num)
    rw [J26,abs_le]
    constructor <;> linarith only [abs_le.mp (w0 x a),abs_le.mp (w0 y b),abs_le.mp e]
  have t0 : |I26 x z|≤4 := by
    have e : (z-x)^2≤4:=by nlinarith [abs_le.mp (show |z-x|≤2 by linarith [abs_sub z x])]
    have f (v : ℝ) (l0 : |v|≤1) : 0≤τ*v^2 ∧ τ*v^2≤1:=
      ⟨mul_nonneg (by linarith [tau_bounds]) (sq_nonneg _),
        (mul_le_of_le_one_right (by linarith [tau_bounds]) (s0 v l0)).trans (by linarith [tau_bounds])⟩
    rw [I26,abs_le]
    constructor <;> linarith only [e,sq_nonneg (z-x),f x l,f z n]
  have h0 : 0≤L25 0 z ∧ L25 0 z≤2 := by
    have d0:=s0 z n
    simp only [L25,sub_zero,add_zero]
    constructor <;> linarith only [mul_le_mul_of_nonneg_right param.1 (sq_nonneg z),
      mul_le_mul_of_nonneg_right param.2.2.1 (sq_nonneg z),
      mul_le_mul_of_nonneg_right param.2.1 (sq_nonneg z),
      mul_le_mul_of_nonneg_right param.2.2.2.1 (sq_nonneg z),d0,sq_nonneg z]
  have d1 : |(p-2)*D25 0 z|≤2:=by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (g z n)).trans (by rw [abs_le];constructor <;> linarith [hp.1,hp.2])
  have d2 : |(1-p)*J26 x z|≤4:=by
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (by rw [abs_le];constructor <;> linarith [hp.1,hp.2])).trans (j x z l n)
  rw [rest26,abs_le]
  constructor <;> linarith only [abs_le.mp (g y m),abs_le.mp d1,h0,abs_le.mp t0,abs_le.mp (j x y l m),
    abs_le.mp d2,abs_le.mp (j y z m n)]

#print axioms rest_bound26
end
end LimitPath
