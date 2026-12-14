import Metric
import Mathlib.Analysis.SpecialFunctions.Integrals
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
open Finset

def Sm (f : ℝ → ℝ) := ∀ x y, f x ≤ f y + |x-y|
variable {f g : ℝ → ℝ} {d e : D} {n : ℕ} {c : ℝ}

theorem Sm.cont (h : Sm f) : Continuous f := by
  suffices LipschitzWith 1 f from this.continuous
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simp only [Real.dist_eq, NNReal.coe_one, one_mul]
  rw [abs_le]
  have t := h y x
  rw [abs_sub_comm y x] at t
  constructor <;> linarith [h x y]

def unit (f : ℝ → ℝ) := ∫ x in (0:ℝ)..1, f x
def area (d : D) := unit fun x => unit (d x)
def pt (n i : ℕ) : ℝ := (i:ℝ) / n
def avg (n : ℕ) (f : ℝ → ℝ) := (∑ i ∈ range n, f (pt n i)) / (n:ℝ)
def square (n : ℕ) (d : D) := avg n fun x => avg n (d x)

theorem unit_le (hf : Sm f) (hg : Sm g) (h : ∀ x, f x ≤ g x+c) :
    unit f ≤ unit g+c := by
  unfold unit
  have a : (∫ x in (0:ℝ)..1, f x) ≤ ∫ x in (0:ℝ)..1, g x+c :=
    intervalIntegral.integral_mono_on (by norm_num) (hf.cont.intervalIntegrable _ _)
      ((hg.cont.add continuous_const).intervalIntegrable _ _) fun i _=>h i
  rw [intervalIntegral.integral_add (hg.cont.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const] at a
  simpa using a

theorem avg_le (hn : 0<n) (h : ∀ x, f x ≤ g x+c) : avg n f ≤ avg n g+c := by
  have m : (0:ℝ)<n := by exact_mod_cast hn
  unfold avg
  have t := Finset.sum_le_sum (s:=range n) (fun i _=>h (pt n i))
  rw [Finset.sum_add_distrib, sum_const, card_range, nsmul_eq_mul] at t
  apply (div_le_iff₀ m).mpr
  rw [add_mul,div_mul_cancel₀ _ m.ne',mul_comm c]
  exact t

theorem cell {a b : ℝ} (h : Sm f) (l : a≤b) :
    (∫ x in a..b, f x) ≤ (b-a)*f a + (b-a)^2/2 := by
  have r : (∫ x in a..b, f x) ≤ ∫ x in a..b, x+(f a-a) := by
    refine intervalIntegral.integral_mono_on l (h.cont.intervalIntegrable _ _)
      ((continuous_id.add continuous_const).intervalIntegrable _ _) ?_
    intro x hx
    have t := h x a
    rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at t
    change f x ≤ x + (f a-a)
    linarith
  rw [intervalIntegral.integral_add (f:=fun x : ℝ=>x) (continuous_id.intervalIntegrable _ _)
    (continuous_const.intervalIntegrable _ _),integral_id,intervalIntegral.integral_const,
    smul_eq_mul] at r
  linarith

theorem quad_up (hn : 0<n) (h : Sm f) : unit f ≤ avg n f+1/(2*n:ℝ) := by
  have m : (0:ℝ)<n := by exact_mod_cast hn
  have t (i : ℕ) : pt n (i+1)-pt n i=1/(n:ℝ) := by unfold pt;push_cast;ring
  have a (i : ℕ) (_ : i ∈ range n) :
      (∫ x in pt n i..pt n (i+1), f x) ≤ 1/(n:ℝ)*f (pt n i)+(1/(n:ℝ))^2/2 := by
    have l : pt n i≤pt n (i+1) := sub_nonneg.mp ((t i).symm ▸ (by positivity : (0:ℝ)≤1/n))
    simpa only [t] using cell h l
  have r := Finset.sum_le_sum a
  rw [intervalIntegral.sum_integral_adjacent_intervals (fun i _=>h.cont.intervalIntegrable _ _),
      Finset.sum_add_distrib,← Finset.mul_sum,sum_const,card_range,nsmul_eq_mul] at r
  rw [show pt n 0=0 by simp [pt],show pt n n=1 by exact div_self m.ne'] at r
  unfold unit avg
  refine r.trans_eq ?_
  field_simp
  ring

theorem quad_down (hn : 0<n) (h : Sm f) : avg n f ≤ unit f+1/(2*n:ℝ) := by
  have k : Sm (fun x => -f x) := by
    intro x y
    have a := h y x
    rw [abs_sub_comm y x] at a
    change -f x ≤ -f y+|x-y|
    linarith
  have t := quad_up hn k
  unfold unit avg at *
  rw [intervalIntegral.integral_neg,Finset.sum_neg_distrib,neg_div] at t
  linarith

structure Regular (d : D) : Prop where
  row : ∀ x, Sm (d x)
  col : ∀ y, Sm (fun x=>d x y)

theorem regular {ι : Type} (u : ι → Edge) (s : List ι) {w : ℝ} (h : 0≤w) :
    Regular (metric u w s) := by
  have t := good u s h
  constructor
  · intro x y z
    linarith [t.tri x z y,direct u w s z y,abs_sub_comm y z]
  · intro x y z
    linarith [t.tri y z x,direct u w s y z]

theorem Regular.rows (h : Regular d) : Sm (fun x=>unit (d x)) :=
  fun x y => unit_le (h.row x) (h.row y) (fun z=>h.col z x y)

theorem area_le (hd : Regular d) (he : Regular e) (h : ∀ x y, d x y ≤ e x y+c) :
    area d ≤ area e+c :=
  unit_le hd.rows he.rows fun x=>unit_le (hd.row x) (he.row x) (h x)

theorem quadrature (hn : 0<n) (h : Regular d) :
    area d ≤ square n d+1/(n:ℝ) ∧ square n d ≤ area d+1/(n:ℝ) := by
  have a := avg_le hn (f:=fun x=>unit (d x)) (g:=fun x=>avg n (d x))
    (fun x=>quad_up hn (h.row x))
  have b := avg_le hn (f:=fun x=>avg n (d x)) (g:=fun x=>unit (d x))
    (fun x=>quad_down hn (h.row x))
  have m : (0:ℝ)<n := by exact_mod_cast hn
  have r : 1/(n:ℝ)=1/(2*n:ℝ)+1/(2*n:ℝ) := by field_simp;ring
  unfold area square
  constructor <;> linarith only [a,b,quad_up hn h.rows,quad_down hn h.rows,r]
#print axioms quadrature
end
end LimitPath
