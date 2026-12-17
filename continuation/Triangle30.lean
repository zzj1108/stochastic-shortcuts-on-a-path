import Chamber30
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {a x b y s t : ℝ}

structure Local30 (s t a x : ℝ) : Prop where
  s0 : 9/16 ≤ s
  s1 : s ≤ 1
  t0 : 9/16 ≤ t
  t1 : t ≤ 1
  a0 : 18/100 ≤ a
  a1 : a ≤ 9/40
  x0 : 64/100 ≤ x
  x1 : x ≤ 93/100
  first : s=1 ∨ 3/4≤x

theorem scaled30 {m u v : ℝ} (g : 9/16≤m) (h : 0≤u) (k : u≤v) :
    9/16*u ≤ m*v := mul_le_mul g k h (by linarith)

theorem vertex_zero30 (o : Local30 s t a x) (h k : ℝ) :
    (h^2+k^2)/100 ≤ block29 s t a x 0 0 h k := by
  obtain ⟨s0,s1,t0,t1,a0,a1,x0,x1,first⟩:=o
  rcases le_or_gt (3/4:ℝ) x with w|w
  · have g : 39/100≤s*(3-4*a-2*0)/3 := by
      linarith only [scaled30 s0 (by norm_num : (0:ℝ)≤21/10)
        (show 21/10≤3-4*a-2*0 by linarith)]
    have j : 0≤t*(4*x+2*0-3)/3 := by
      have f : 0≤t := by linarith
      have d : 0≤4*x+2*0-3 := by linarith
      positivity
    have l : 7/100≤s*(2-2*(x-a)-(0-0))/4 := by
      linarith only [scaled30 s0 (by norm_num : (0:ℝ)≤1/2)
        (show 1/2≤2-2*(x-a)-(0-0) by linarith)]
    apply le_trans _ (form_mono29 g j l h k)
    unfold form29
    linarith only [sq_nonneg (k-2*h),sq_nonneg h,sq_nonneg k]
  · have se:=first.resolve_right (not_le.mpr w)
    have g : 7/10≤s*(3-4*a-2*0)/3 := by rw [se];linarith
    have j : -11/75≤t*(4*x+2*0-3)/3 := by
      have f : 0≤t := by linarith
      linarith only [mul_le_mul_of_nonneg_left
        (show -11/25≤4*x+2*0-3 by linarith) f,t1]
    have l : 43/200≤s*(2-2*(x-a)-(0-0))/4 := by rw [se];linarith
    apply le_trans _ (form_mono29 g j l h k)
    unfold form29
    linarith only [sq_nonneg (k-4*h),sq_nonneg h,sq_nonneg k]

theorem vertex_one30 (o : Local30 s t a x) (h k : ℝ) :
    (h^2+k^2)/100 ≤ block29 s t a x 1 1 h k := by
  obtain ⟨s0,s1,t0,t1,a0,a1,x0,x1,_⟩:=o
  have g : 1/100≤s*(3-4*a-2*1)/3 := by
    linarith only [scaled30 s0 (by norm_num : (0:ℝ)≤1/10)
      (show 1/10≤3-4*a-2*1 by linarith)]
  have j : 1/100≤t*(4*x+2*1-3)/3 := by
    linarith only [scaled30 t0 (by norm_num : (0:ℝ)≤1/10)
      (show 1/10≤4*x+2*1-3 by linarith)]
  have l : 0≤s*(2-2*(x-a)-(1-1))/4 := by
    have d : 0≤2-2*(x-a)-(1-1) := by linarith
    have f : 0≤s := by linarith
    positivity
  apply le_trans _ (form_mono29 g j l h k)
  unfold form29; exact le_of_eq (by ring)

theorem vertex_cross30 (o : Local30 s t a x) (h k : ℝ) :
    (h^2+k^2)/100 ≤ block29 s t a x 0 1 h k := by
  obtain ⟨s0,s1,t0,t1,a0,a1,x0,x1,_⟩:=o
  have g : 28/100≤s*(3-4*a-2*0)/3 := by
    linarith only [scaled30 s0 (by norm_num : (0:ℝ)≤2)
      (show 2≤3-4*a-2*0 by linarith)]
  have j : 28/100≤t*(4*x+2*1-3)/3 := by
    linarith only [scaled30 t0 (by norm_num : (0:ℝ)≤3/2)
      (show 3/2≤4*x+2*1-3 by linarith)]
  have l : -1/8≤s*(2-2*(x-a)-(1-0))/4 := by
    have f : 0≤s := by linarith
    linarith only [mul_le_mul_of_nonneg_left (show -1/2≤2-2*(x-a)-(1-0) by linarith) f,s1]
  apply le_trans _ (form_mono29 g j l h k)
  unfold form29
  linarith only [sq_nonneg (k+h),sq_nonneg h,sq_nonneg k]

/-- Barycentric interpolation on the closed triangle of competing endpoints. -/
theorem triangle30 (o : Local30 s t a x) (i : 0≤b) (j : b≤y) (l : y≤1) (h k : ℝ) :
    (h^2+k^2)/100 ≤ block29 s t a x b y h k := by
  have e : block29 s t a x b y h k =
      (1-y)*block29 s t a x 0 0 h k + (y-b)*block29 s t a x 0 1 h k +
      b*block29 s t a x 1 1 h k := by unfold block29 form29; ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (vertex_zero30 o h k) (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left (vertex_cross30 o h k) (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_left (vertex_one30 o h k) i]

#print axioms triangle30
end
end LimitPath
