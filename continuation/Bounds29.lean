import RecurrenceMain
import Mathlib.Analysis.Complex.Basic
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

abbrev C4 := ℂ × ℂ × ℂ × ℂ
def Box29 (u : C4) : Prop :=
  ‖u.1‖ ≤ 1 ∧ ‖u.2.1‖ ≤ 2 ∧ ‖u.2.2.1‖ ≤ 1 ∧ ‖u.2.2.2‖ ≤ 4

/-- A componentwise bound, a Lipschitz estimate in the max norm,
and preservation of complex differentiability. -/
structure Cert29 (f : C4 → ℂ) (m l : ℝ) : Prop where
  size : 0 ≤ m
  lip : 0 ≤ l
  val : ∀ u, Box29 u → ‖f u‖ ≤ m
  diff : ∀ u v, Box29 u → Box29 v → ‖f u - f v‖ ≤ l * ‖u - v‖
  hol : ∀ u : ℂ → C4, Differentiable ℂ u → Differentiable ℂ (fun p => f (u p))

namespace Cert29
variable {f g : C4 → ℂ} {m l a b : ℝ}
theorem const {r : ℝ} (h : |r| ≤ m) : Cert29 (fun _ => (r : ℂ)) m 0 := by
  refine ⟨(abs_nonneg _).trans h,le_rfl,fun _ _=>?_,fun _ _ _ _=>?_,fun _ _=>?_⟩
  · simpa only [Complex.norm_real,Real.norm_eq_abs] using h
  · simp
  · exact differentiable_const _

theorem weaken (h : Cert29 f m l) (hm : m ≤ a) (hl : l ≤ b) : Cert29 f a b :=
  ⟨h.size.trans hm,h.lip.trans hl, fun u t => (h.val u t).trans hm,
    fun u v t s => (h.diff u v t s).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),h.hol⟩

theorem add (h : Cert29 f m l) (k : Cert29 g a b) :
    Cert29 (fun u => f u+g u) (m+a) (l+b) := by
  refine ⟨add_nonneg h.size k.size,add_nonneg h.lip k.lip,fun u t=>?_,fun u v t s=>?_,
    fun u e => (h.hol u e).add (k.hol u e)⟩
  · exact (norm_add_le _ _).trans (add_le_add (h.val _ t) (k.val _ t))
  · rw [show f u+g u-(f v+g v)=(f u-f v)+(g u-g v) by abel,add_mul]
    exact (norm_add_le _ _).trans (add_le_add (h.diff _ _ t s) (k.diff _ _ t s))

theorem mul (h : Cert29 f m l) (k : Cert29 g a b) :
    Cert29 (fun u => f u*g u) (m*a) (l*a+m*b) := by
  refine ⟨mul_nonneg h.size k.size,add_nonneg (mul_nonneg h.lip k.size) (mul_nonneg h.size k.lip),
    fun u t=>?_,fun u v t s=>?_,fun u e => (h.hol u e).mul (k.hol u e)⟩
  · rw [norm_mul]
    exact mul_le_mul (h.val _ t) (k.val _ t) (norm_nonneg _) h.size
  · have w : f u*g u-f v*g v=(f u-f v)*g u+f v*(g u-g v) := by ring
    rw [w,show (l*a+m*b)*‖u-v‖=l*‖u-v‖*a+m*(b*‖u-v‖) by ring]
    refine (norm_add_le _ _).trans (add_le_add ?_ ?_) <;> rw [norm_mul]
    · exact mul_le_mul (h.diff _ _ t s) (k.val _ t) (norm_nonneg _) (mul_nonneg h.lip (norm_nonneg _))
    · exact mul_le_mul (h.val _ s) (k.diff _ _ t s) (norm_nonneg _) h.size

theorem boxDiff (u v : C4) :
    ‖u.1-v.1‖≤‖u-v‖ ∧ ‖u.2.1-v.2.1‖≤‖u-v‖ ∧
    ‖u.2.2.1-v.2.2.1‖≤‖u-v‖ ∧ ‖u.2.2.2-v.2.2.2‖≤‖u-v‖ := by
  have e : ‖u-v‖≤‖u-v‖ := le_rfl
  simpa only [Prod.norm_def,Prod.fst_sub,Prod.snd_sub,max_le_iff] using e

theorem va : Cert29 (fun u => u.1) 1 1 := by
  refine ⟨by norm_num,by norm_num,fun u h=>h.1,fun u v _ _=>?_,fun u h=>?_⟩
  · rw [one_mul]; exact (boxDiff u v).1
  · exact h.fst

theorem vx : Cert29 (fun u => u.2.1) 2 1 := by
  refine ⟨by norm_num,by norm_num,fun u h=>h.2.1,fun u v _ _=>?_,fun u h=>?_⟩
  · rw [one_mul]; exact (boxDiff u v).2.1
  · exact h.snd.fst

theorem vy : Cert29 (fun u => u.2.2.1) 1 1 := by
  refine ⟨by norm_num,by norm_num,fun u h=>h.2.2.1,fun u v _ _=>?_,fun u h=>?_⟩
  · rw [one_mul]; exact (boxDiff u v).2.2.1
  · exact h.snd.snd.fst

theorem vz : Cert29 (fun u => u.2.2.2) 4 1 := by
  refine ⟨by norm_num,by norm_num,fun u h=>h.2.2.2,fun u v _ _=>?_,fun u h=>?_⟩
  · rw [one_mul]; exact (boxDiff u v).2.2.2
  · exact h.snd.snd.snd
end Cert29

theorem sqrt29 : 141421356/100000000 < Real.sqrt 2 ∧ Real.sqrt 2 < 141421357/100000000 := by
  have t:=Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have a:=Real.sqrt_nonneg 2
  constructor <;> nlinarith
#print axioms Cert29.mul
end
end LimitPath
