import Bounds29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

/-- Accumulate a polynomial in the parameter in descending order. -/
structure Layer29 (f : ℂ → C4 → ℂ) (m l : ℝ) : Prop where
  size : 0 ≤ m
  lip : 0 ≤ l
  val : ∀ p : ℂ, ‖p‖ ≤ 251/2000 → ∀ u, Box29 u → ‖f p u‖ ≤ m
  diff : ∀ p : ℂ, ‖p‖ ≤ 251/2000 → ∀ u v, Box29 u → Box29 v →
    ‖f p u - f p v‖ ≤ l * ‖u - v‖
  hol : ∀ u : ℂ → C4, Differentiable ℂ u → Differentiable ℂ (fun p => f p (u p))

namespace Layer29
variable {f : C4 → ℂ} {g : ℂ → C4 → ℂ} {m l a b : ℝ}
theorem start (h : Cert29 f m l) : Layer29 (fun _ => f) m l :=
  ⟨h.size,h.lip,fun _ _=>h.val,fun _ _=>h.diff,h.hol⟩

theorem step (h : Cert29 f m l) (k : Layer29 g a b) :
    Layer29 (fun p u=>f u + p * g p u) (m+251/2000*a) (l+251/2000*b) := by
  refine ⟨add_nonneg h.size (mul_nonneg (by norm_num) k.size),
    add_nonneg h.lip (mul_nonneg (by norm_num) k.lip),fun p hp u t=>?_,fun p hp u v t s=>?_,
    fun u e => (h.hol u e).add (differentiable_id.mul (k.hol u e))⟩
  · refine (norm_add_le _ _).trans (add_le_add (h.val _ t) ?_)
    rw [norm_mul]
    exact mul_le_mul hp (k.val p hp _ t) (norm_nonneg _) (by norm_num)
  · rw [show f u+p*g p u-(f v+p*g p v)=(f u-f v)+p*(g p u-g p v) by ring, add_mul, mul_assoc]
    refine (norm_add_le _ _).trans (add_le_add (h.diff _ _ t s) ?_)
    rw [norm_mul]
    exact mul_le_mul hp (k.diff p hp _ _ t s) (norm_nonneg _) (by norm_num)

theorem weaken (k : Layer29 g m l) (hm : m ≤ a) (hl : l ≤ b) : Layer29 g a b :=
  ⟨k.size.trans hm,k.lip.trans hl,fun p hp _ t => (k.val p hp _ t).trans hm,
    fun p hp _ _ t s => (k.diff p hp _ _ t s).trans (mul_le_mul_of_nonneg_right hl (norm_nonneg _)),k.hol⟩

theorem contract {r : ℝ} (k : Layer29 g m (31/4)) (p : ℂ) (hp : ‖p‖≤251/2000)
    (u v : C4) (hu : Box29 u) (hv : Box29 v) :
    ‖((r : ℂ)+p*g p u)-((r : ℂ)+p*g p v)‖ ≤ 31/4 * ‖p‖ * ‖u-v‖ := by
  rw [add_sub_add_left_eq_sub,←mul_sub,norm_mul,mul_comm (31/4:ℝ),mul_assoc]
  exact mul_le_mul_of_nonneg_left (k.diff p hp u v hu hv) (norm_nonneg _)
end Layer29
#print axioms Layer29.step
end
end LimitPath
