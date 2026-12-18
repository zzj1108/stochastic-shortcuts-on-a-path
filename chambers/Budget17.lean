import Limits17
import Tiling
set_option autoImplicit false
set_option maxHeartbeats 12000000
namespace LimitPath
noncomputable section
variable {w v : Trio} {p m : ℝ}

def ceiling17 (r : ℝ) := 59914/10^5 + 6716/10^5*r + 5507/10^5*r^2
def odds17 (p : ℝ) := p/(1-p)
def expense17 (p : ℝ) := p*(1-p)^2

theorem odds_range17 (l : 0<p) (r : p≤2/5) :
    0≤odds17 p ∧ odds17 p≤2/3 := by
  have u : 0<1-p:=by linarith
  unfold odds17
  exact ⟨by positivity,(div_le_iff₀ u).mpr (by linarith)⟩

theorem ceiling_mono17 {r s : ℝ} (l : 0≤r) (g : r≤s) :
    ceiling17 r≤ceiling17 s := by
  unfold ceiling17
  nlinarith [mul_nonneg (sub_nonneg.mpr g) (show 0≤s+r by linarith)]

theorem normE17 (w : Trio) (u : p<1) :
    energy w p=(1-p)^3*area base+expense17 p*(S w + odds17 p*T w + odds17 p^2*U w) := by
  have g:=expansion w p
  unfold refCost at g
  have n : 1-p≠0:=by linarith
  have f : expense17 p*odds17 p=p^2*(1-p):=by
    unfold expense17 odds17;field_simp;ring
  have t : expense17 p*(odds17 p)^2=p^3:=by
    unfold expense17 odds17;field_simp;ring
  rw [mul_add (expense17 p),mul_add (expense17 p),← mul_assoc (expense17 p) (odds17 p),
    ← mul_assoc (expense17 p) (odds17 p^2),f,t]
  unfold expense17
  linarith only [g]

theorem budget17 (l : 0<p) (u : p<1)
    (a : S v≤59914/10^5) (b : T v≤49181/10^5) (c : U v≤13181/10^5)
    (d : 3*(14155/10^5)≤T w) (e : 7674/10^5≤U w)
    (q : energy w p≤energy v p+expense17 p*m) :
    S w≤ceiling17 (odds17 p)+m := by
  have n : 0<1-p:=by linarith
  have t : 0<expense17 p:=by unfold expense17;positivity
  have r : 0≤odds17 p:=by unfold odds17;positivity
  rw [normE17 w u,normE17 v u,add_assoc ((1-p)^3*area base),add_le_add_iff_left,← mul_add (expense17 p) _ m] at q
  have z:=le_of_mul_le_mul_left q t
  unfold ceiling17
  linarith only [z,a,mul_le_mul_of_nonneg_left b r,mul_le_mul_of_nonneg_left c (sq_nonneg (odds17 p)),
    mul_le_mul_of_nonneg_left d r,mul_le_mul_of_nonneg_left e (sq_nonneg (odds17 p))]

theorem intersection17 (v : w∈box 3) (g : S w<67014/10^5) (i j : Fin 3) :
    (67014/10^5-S w)/(2427/10^4)≤(w i).2-(w j).1 := by
  have h:=(spans17 straight_area v i j).1
  rw [div_le_iff₀ (by norm_num : (0:ℝ)<2427/10^4)]
  rcases max_choice 0 ((w i).2-(w j).1) with u|u <;> rw [u] at h <;> linarith

#print axioms budget17
#print axioms intersection17
end
end LimitPath
