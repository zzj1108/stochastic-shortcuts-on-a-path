import Ladder
import Mathlib.Data.Real.Sqrt
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace Ladder
noncomputable section
def slope (k : ℝ) := 7*k^2+k+2
def disc (k : ℝ) := (slope k)^2-8*k*(10*k^2+4*k)
def leftRoot (k : ℝ) := (slope k-Real.sqrt (disc k))/(4*k)
def rightRoot (k : ℝ) := (slope k+Real.sqrt (disc k))/(4*k)

theorem roots {k : ℝ} (h : 2≤k) :
    0<disc k ∧ 0<leftRoot k ∧ leftRoot k<3 ∧ 3<rightRoot k ∧
    ∀ x : ℝ, q_slide k x=2*k*(x-leftRoot k)*(rightRoot k-x) := by
  have m : 0<4*k := by linarith
  have s : 0<slope k := by unfold slope;nlinarith
  have e : (12*k-slope k)^2<disc k := by
    have q : 0<11*k^2-19*k+6 := by nlinarith
    have r := mul_pos m q
    unfold disc slope;linarith only [r]
  have z := lt_of_le_of_lt (sq_nonneg _) e
  have c := Real.sq_sqrt z.le
  have v := Real.sqrt_nonneg (disc k)
  have r : disc k<(slope k)^2 := by
    unfold disc
    have p : 0<k := by linarith
    exact sub_lt_self _ (by positivity)
  unfold leftRoot rightRoot
  refine ⟨z,div_pos (sub_pos.mpr (by nlinarith)) m,?_,?_,?_⟩
  · rw [div_lt_iff₀ m];nlinarith
  · rw [lt_div_iff₀ m];nlinarith
  · intro x
    have eq : 8*k*q_slide k x=disc k-(4*k*x-slope k)^2 := by unfold q_slide disc slope;ring
    apply mul_left_cancel₀ (by linarith : 8*k≠0)
    rw [eq,← c]
    have n : k≠0 := by linarith
    field_simp
    ring_nf
    rw [c];ring

theorem crossings {t : ℤ} (u : 2≤t) {p : ℝ} (h : 0<p) (l : p<1) :
    let a := leftRoot t
    let b := rightRoot t
    let A := expected (8*t+2) (base t) p
    let B := expected (8*t+2) (slide t) p
    (B<A ↔ a<odds p ∧ odds p<b) ∧
    (A=B ↔ odds p=a ∨ odds p=b) ∧
    (A<B ↔ odds p<a ∨ b<odds p) := by
  intro a b A B
  obtain ⟨_,_,w,z,f⟩ := roots (by exact_mod_cast u : (2:ℝ)≤t)
  have d : a<b := w.trans z
  have k : (0:ℝ)<t := by exact_mod_cast (by omega : 0<t)
  let m := p*(1-p)^2*t
  have pos : 0<m := mul_pos (mul_pos h (pow_pos (sub_pos.mpr l) _)) k
  have eq : A-B=m*(odds p-a)*(b-odds p) := by
    unfold A B m a b
    rw [factor _ _ _ l]
    have q := (formula_slide u (odds p)).trans (f (odds p))
    linarith only [congrArg (fun y:ℝ=>p*(1-p)^2*y) q]
  rcases lt_trichotomy (odds p) a with i|i|i
  · have e := mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg pos (sub_neg.mpr i)) (sub_pos.mpr (i.trans d))
    have j : A<B := by linarith
    simp [j,j.ne,not_lt.mpr j.le,i,i.ne,not_lt.mpr i.le,(i.trans d).ne]
  · rw [i,sub_self,mul_zero,zero_mul] at eq
    have j := sub_eq_zero.mp eq
    simp [j,i,d,not_lt.mpr d.le]
  rcases lt_trichotomy (odds p) b with j|j|j
  · have e := mul_pos (mul_pos pos (sub_pos.mpr i)) (sub_pos.mpr j)
    have y : B<A := by linarith
    simp [i,j,y,y.ne',not_lt.mpr y.le,i.ne',j.ne,not_lt.mpr i.le,not_lt.mpr j.le]
  · rw [j,sub_self,mul_zero] at eq
    have y := sub_eq_zero.mp eq
    simp [y,j,d,not_lt.mpr d.le]
  · have e := mul_neg_of_pos_of_neg (mul_pos pos (sub_pos.mpr i)) (sub_neg.mpr j)
    have y : A<B := by linarith
    simp [i,j,y,y.ne,not_lt.mpr y.le,i.ne',j.ne',not_lt.mpr j.le]
#print axioms roots
#print axioms crossings
end
end Ladder
