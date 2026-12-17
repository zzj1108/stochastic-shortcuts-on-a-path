import Location29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

variable {a x b y s t : ℝ}

/-- Exact Taylor remainder for one long interval. The two tail weights
can differ because the first and the last open sites have different laws. -/
def form29 (A B C h k : ℝ) := A*h^2+B*k^2+C*(k-h)^2
def block29 (s t a x b y h k : ℝ) :=
  form29 (s*(3-4*a-2*b)/3) (t*(4*x+2*y-3)/3)
    (s*(2-2*(x-a)-(y-b))/4) h k

structure Local29 (s t a x : ℝ) : Prop where
  s0 : 3/4 ≤ s
  s1 : s ≤ 1
  t0 : 3/4 ≤ t
  t1 : t ≤ 1
  a0 : 19/100 ≤ a
  a1 : a ≤ 9/40
  x0 : 69/100 ≤ x
  x1 : x ≤ 93/100

theorem form_mono29 {A B C D E F : ℝ} (i : A≤D) (j : B≤E) (l : C≤F) (h k : ℝ) :
    form29 A B C h k ≤ form29 D E F h k :=
  add_le_add (add_le_add (mul_le_mul_of_nonneg_right i (sq_nonneg _))
    (mul_le_mul_of_nonneg_right j (sq_nonneg _))) (mul_le_mul_of_nonneg_right l (sq_nonneg _))

theorem scaled29 {m u v : ℝ} (g : 3/4≤m) (h : 0≤u) (k : u≤v) :
    3/4*u ≤ m*v := mul_le_mul g k h (by linarith)

theorem vertex_zero29 (o : Local29 s t a x) (h k : ℝ) :
    (h^2+k^2)/40 ≤ block29 s t a x 0 0 h k := by
  obtain ⟨s0,s1,t0,t1,a0,a1,x0,x1⟩:=o
  have g : 1/2≤s*(3-4*a-2*0)/3 := by
    linarith only [scaled29 s0 (by norm_num : (0:ℝ)≤21/10)
      (show 21/10≤3-4*a-2*0 by linarith)]
  rcases le_total (3/4:ℝ) x with w|w
  · have j : 0≤t*(4*x+2*0-3)/3 := by
      have f : 0≤t := by linarith
      have d : 0≤4*x+2*0-3 := by linarith
      positivity
    have l : 9/100≤s*(2-2*(x-a)-(0-0))/4 := by
      linarith only [scaled29 s0 (by norm_num : (0:ℝ)≤13/25)
        (show 13/25≤2-2*(x-a)-(0-0) by linarith)]
    apply le_trans _ (form_mono29 g j l h k)
    unfold form29
    linarith only [sq_nonneg (k-2*h),sq_nonneg h,sq_nonneg k]
  · have j : -2/25≤t*(4*x+2*0-3)/3 := by
      have f : 0≤t := by linarith
      linarith only [mul_le_mul_of_nonneg_left
        (show -6/25≤4*x+2*0-3 by linarith) f,t1]
    have l : 33/200≤s*(2-2*(x-a)-(0-0))/4 := by
      linarith only [scaled29 s0 (by norm_num : (0:ℝ)≤22/25)
        (show 22/25≤2-2*(x-a)-(0-0) by linarith)]
    apply le_trans _ (form_mono29 g j l h k)
    unfold form29
    linarith only [sq_nonneg (k-3*h),sq_nonneg h,sq_nonneg k]

theorem vertex_one29 (o : Local29 s t a x) (h k : ℝ) :
    (h^2+k^2)/40 ≤ block29 s t a x 1 1 h k := by
  obtain ⟨s0,s1,t0,t1,a0,a1,x0,x1⟩:=o
  have g : 1/40≤s*(3-4*a-2*1)/3 := by
    linarith only [scaled29 s0 (by norm_num : (0:ℝ)≤1/10)
      (show 1/10≤3-4*a-2*1 by linarith)]
  have j : 1/40≤t*(4*x+2*1-3)/3 := by
    linarith only [scaled29 t0 (by norm_num : (0:ℝ)≤1/10)
      (show 1/10≤4*x+2*1-3 by linarith)]
  have l : 0≤s*(2-2*(x-a)-(1-1))/4 := by
    have d : 0≤2-2*(x-a)-(1-1) := by linarith
    have f : 0≤s := by linarith
    positivity
  apply le_trans _ (form_mono29 g j l h k)
  unfold form29; exact le_of_eq (by ring)

theorem vertex_cross29 (o : Local29 s t a x) (h k : ℝ) :
    (h^2+k^2)/40 ≤ block29 s t a x 0 1 h k := by
  obtain ⟨s0,s1,t0,t1,a0,a1,x0,x1⟩:=o
  have g : 2/5≤s*(3-4*a-2*0)/3 := by
    linarith only [scaled29 s0 (by norm_num : (0:ℝ)≤2)
      (show 2≤3-4*a-2*0 by linarith)]
  have j : 2/5≤t*(4*x+2*1-3)/3 := by
    linarith only [scaled29 t0 (by norm_num : (0:ℝ)≤8/5)
      (show 8/5≤4*x+2*1-3 by linarith)]
  have l : -3/25≤s*(2-2*(x-a)-(1-0))/4 := by
    have f : 0≤s := by linarith
    linarith only [mul_le_mul_of_nonneg_left (show -12/25≤2-2*(x-a)-(1-0) by linarith) f,s1]
  apply le_trans _ (form_mono29 g j l h k)
  unfold form29
  linarith only [sq_nonneg (k+h),sq_nonneg h,sq_nonneg k]

/-- Barycentric interpolation on the closed triangle of competing endpoints. -/
theorem triangle29 (o : Local29 s t a x) (i : 0≤b) (j : b≤y) (l : y≤1) (h k : ℝ) :
    (h^2+k^2)/40 ≤ block29 s t a x b y h k := by
  have e : block29 s t a x b y h k =
      (1-y)*block29 s t a x 0 0 h k + (y-b)*block29 s t a x 0 1 h k +
      b*block29 s t a x 1 1 h k := by unfold block29 form29; ring
  rw [e]
  linarith only [mul_le_mul_of_nonneg_left (vertex_zero29 o h k) (sub_nonneg.mpr l),
    mul_le_mul_of_nonneg_left (vertex_cross29 o h k) (sub_nonneg.mpr j),
    mul_le_mul_of_nonneg_left (vertex_one29 o h k) i]

#print axioms triangle29
end
end LimitPath
