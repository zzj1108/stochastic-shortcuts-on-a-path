import Region17
import Finite15
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {n : ℕ} {v : Plan n 3}

theorem rounded_bound17 (hn : 100≤n) (o : Near v (1/4) 0) :
    S (draw v)≤ceiling17 (1/3)+224/(9*(n:ℝ)) := by
  have q:=improved_rounding hn (by constructor <;> norm_num) o last_spread
  rw [add_zero] at q
  rw [show (1:ℝ)/3=odds17 (1/4) by norm_num [odds17]]
  apply score_bound17 (drawn o.1) (by norm_num) (by norm_num)
  have u : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
  rw [show expense17 (1/4)*(224/(9*(n:ℝ)))=(2+6*(1/4))/(n:ℝ) by
    unfold expense17;field_simp;ring]
  exact q

theorem grid_core17 (hn : 600≤n) (o : Near v (1/4) 0) (i j : Fin 3) :
    4/1000 < (draw v i).2-(draw v j).1 ∧
    (1400≤n → 1/10 < (draw v i).2-(draw v j).1) ∧
    (55000≤n → 19/100 < (draw v i).2-(draw v j).1) ∧
    (335000≤n → Centered17 (draw v)) := by
  have f:=rounded_bound17 (by omega) o
  have pos : 0<9*(n:ℝ):=by
    have : 0<(n:ℝ):=by exact_mod_cast (show 0<n by omega)
    positivity
  have t {m : ℕ} (h : m≤n) (k : ℝ) (l : 0≤k) (g : 224≤k*(9*(m:ℝ))) :
      S (draw v)≤ceiling17 (1/3)+k:=by
    apply f.trans
    apply add_le_add le_rfl
    rw [div_le_iff₀ pos]
    apply g.trans
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)) l
  have a:=t hn (224/(9*600)) (by norm_num) (by norm_num)
  unfold ceiling17 at a
  have b:=intersection17 (drawn o.1) (by linarith only [a]) i j
  refine ⟨by linarith only [a,b],?_,?_,?_⟩
  · intro l
    have r:=t l (224/(9*1400)) (by norm_num) (by norm_num)
    unfold ceiling17 at r
    linarith only [r,b]
  · intro l
    have r:=t l (224/(9*55000)) (by norm_num) (by norm_num)
    unfold ceiling17 at r
    apply lt_of_not_ge
    intro u
    linarith only [r,(spans17 straight_area (drawn o.1) i j).2 u]
  · intro l
    have r:=t l (224/(9*335000)) (by norm_num) (by norm_num)
    unfold ceiling17 at r
    exact pin17 straight_area (drawn o.1) (by linarith only [r])

#print axioms grid_core17
end
end LimitPath
