import Single
import Model
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section

def τ : ℝ := 2-Real.sqrt 2
def center (t : ℝ) : Edge := ((1-t)/2,(1+t)/2)
def anchor := center τ
def valid (e : Edge) := 0≤e.1 ∧ e.1≤e.2 ∧ e.2≤1
def delta (e f : Edge) := |e.1-f.1|+|e.2-f.2|
def radius (e : Edge) := delta e anchor

theorem tau_bounds : 29/50 ≤ τ ∧ τ ≤ 3/5 := by
  have s := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have t := Real.sqrt_nonneg 2
  unfold τ
  constructor <;> nlinarith
theorem tau_eq : τ^2-4*τ+2=0 := by
  unfold τ
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem center_valid {t : ℝ} (h : 0≤t) (g : t≤1) : valid (center t) := by
  simp only [valid,center]
  exact ⟨by linarith,by linarith,by linarith⟩
theorem anchor_valid : valid anchor := center_valid (by linarith [tau_bounds.1]) (by linarith [tau_bounds.2])
theorem valid_of_mem {k : ℕ} {u : Layout k} (hu : u∈box k) (i : Fin k) : valid (u i) :=
  ⟨(hu.1.1 i).1,hu.2 i,(hu.1.2 i).2⟩
theorem mem_of_valid {k : ℕ} {u : Layout k} (h : ∀ i, valid (u i)) : u∈box k :=
  ⟨⟨fun i=>⟨(h i).1,(h i).1.trans (h i).2.1⟩,
    fun i=>⟨(h i).2.1.trans (h i).2.2,(h i).2.2⟩⟩,fun i=>(h i).2.1⟩

theorem delta_nn (e f : Edge) : 0≤delta e f := add_nonneg (abs_nonneg _) (abs_nonneg _)
theorem delta_sym (e f : Edge) : delta e f=delta f e := by
  unfold delta;rw [abs_sub_comm e.1,abs_sub_comm e.2]
theorem delta_tri (e f g : Edge) : delta e g ≤ delta e f+delta f g := by
  unfold delta
  linarith [abs_sub_le e.1 f.1 g.1,abs_sub_le e.2 f.2 g.2]
theorem rad_shape (a b : ℝ) : radius (a,b)=max |b-a-τ| |a+b-1| := by
  simp only [radius,delta,anchor,center]
  rcases le_total 0 (a-(1-τ)/2) with h|h <;>
    rcases le_total 0 (b-(1+τ)/2) with k|k
  · rw [abs_of_nonneg h,abs_of_nonneg k,abs_of_nonneg (by linarith : 0≤a+b-1),
      max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)];ring
  · rw [abs_of_nonneg h,abs_of_nonpos k,abs_of_nonpos (by linarith : b-a-τ≤0),
      max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)];ring
  · rw [abs_of_nonpos h,abs_of_nonneg k,abs_of_nonneg (by linarith : 0≤b-a-τ),
      max_eq_left (abs_le.mpr ⟨by linarith,by linarith⟩)];ring
  · rw [abs_of_nonpos h,abs_of_nonpos k,abs_of_nonpos (by linarith : a+b-1≤0),
      max_eq_right (abs_le.mpr ⟨by linarith,by linarith⟩)];ring

theorem gap_formula {a b : ℝ} (h : valid (a,b)) :
    single (a,b)-single anchor =
    (b-a-τ)^2*(6-(b-a)-2*τ)/12+(b-a)*(a+b-1)^2/2 := by
  have u := anchor_valid
  rw [single_formula h.1 h.2.1 h.2.2,show anchor=(anchor.1,anchor.2) from rfl,
    single_formula u.1 u.2.1 u.2.2]
  unfold gain
  simp only [anchor,center]
  have m := congrArg (fun x : ℝ=>(τ-(b-a))/4*x) tau_eq
  dsimp only at m
  linarith only [m]

theorem coercive {e : Edge} (h : valid e) : radius e ^ 2/8 ≤ single e - single anchor := by
  obtain ⟨a,b⟩ := e
  rw [gap_formula h,rad_shape]
  simp only [valid] at h
  have t := tau_bounds
  have q : 0≤(b-a)*(a+b-1)^2 := mul_nonneg (by linarith) (sq_nonneg _)
  have v := sq_nonneg (b-a-τ)
  have l : 3/10*(b-a-τ)^2 ≤ (b-a-τ)^2*(6-(b-a)-2*τ)/12 := by
    nlinarith only [mul_nonneg v (by linarith : 0≤6-(b-a)-2*τ-36/10)]
  rcases max_choice |b-a-τ| |a+b-1| with g|g <;> rw [g,sq_abs]
  · linarith
  rcases le_total (1/4:ℝ) (b-a) with m|m
  · nlinarith only [l,v,mul_nonneg (sub_nonneg.mpr m) (sq_nonneg (a+b-1))]
  have u : (a+b-1)^2 ≤ 1 := by nlinarith [show 0≤(a+b)*(2-(a+b)) from mul_nonneg (by linarith) (by linarith)]
  have j : 3/8*(b-a-τ)^2 ≤ (b-a-τ)^2*(6-(b-a)-2*τ)/12 := by
    nlinarith only [mul_nonneg v (by linarith : 0≤6-(b-a)-2*τ-9/2)]
  have P : 1/8 ≤ 3/8*(b-a-τ)^2 + (b-a)/2 := by
    nlinarith [sq_nonneg (b-a-τ+29/50)]
  nlinarith only [j,P,mul_nonneg (by linarith : 0≤1/8-(b-a)/2) (sub_nonneg.mpr u)]

theorem anchor_min {e : Edge} (h : valid e) : single anchor ≤ single e := by
  linarith [coercive h,sq_nonneg (radius e)]
theorem unique_anchor {e : Edge} (h : valid e) (eq : single e≤single anchor) : e=anchor := by
  have g : radius e=0 := by nlinarith [coercive h,sq_nonneg (radius e)]
  unfold radius delta at g
  have l := abs_nonneg (e.1-anchor.1)
  have r := abs_nonneg (e.2-anchor.2)
  exact Prod.ext (sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |e.1-anchor.1|=0)))
    (sub_eq_zero.mp (abs_eq_zero.mp (by linarith : |e.2-anchor.2|=0)))

theorem widen {s : ℝ} (hs : 0≤s) (ht : s≤1/10) :
    single (center (τ+s))-single anchor ≤ 3/8*s^2 := by
  have h := center_valid (t:=τ+s) (by linarith [tau_bounds.1]) (by linarith [tau_bounds.2])
  unfold center at *
  rw [gap_formula h]
  nlinarith only [mul_nonneg (sq_nonneg s) (by linarith [tau_bounds.1] : 0≤3*τ+s-3/2)]
#print axioms gap_formula
#print axioms coercive
#print axioms unique_anchor
#print axioms widen
end
end LimitPath
