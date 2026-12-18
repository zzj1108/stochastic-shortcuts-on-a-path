import ProfileMain
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {e f g j : Edge} {r d : ℝ}

theorem coordinates (e f : Edge) : |dt e-dt f|≤delta e f ∧ |dz e-dz f|≤delta e f := by
  have h := abs_le.mp (le_refl |e.1-f.1|)
  have k := abs_le.mp (le_refl |e.2-f.2|)
  unfold dt dz delta
  simp only [abs_le]
  exact ⟨⟨by linarith,by linarith⟩,⟨by linarith,by linarith⟩⟩

theorem unitShift (e f g j : Edge) (x y : ℝ) :
    two e f x y ≤ two g j x y + (delta e g+delta f j) ∧
    onlyEdge e x y ≤ onlyEdge g x y+delta e g := by
  let u : Layout 2:=fun i=>if i=0 then e else f
  let v : Layout 2:=fun i=>if i=0 then g else j
  have h := state_shift u v [1,0] le_rfl x y (w:=0)
  have k := state_shift u v [0] le_rfl x y (w:=0)
  have t : total (shift u v) [1,0]=delta e g+delta f j := by
    simp [total,shift,u,v,delta,abs_sub_comm g.1 e.1,abs_sub_comm j.1 f.1]
    ring
  have s : total (shift u v) [0]=delta e g := by
    simp [total,shift,u,v,delta,abs_sub_comm g.1 e.1]
  rw [t] at h
  rw [s] at k
  exact ⟨h,k⟩

structure Slide (e f g j : Edge) (r d : ℝ) : Prop where
  w : Window e f r
  v : Window g j r
  a : delta e g ≤ d
  b : delta f j ≤ d

theorem Slide.nn (s : Slide e f g j r d) : 0≤d := (delta_nn _ _).trans s.a

def diffSave (e f g j : Edge) (x y : ℝ) := save e f x y-save g j x y
theorem Slide.bound (s : Slide e f g j r d) (x y : ℝ) : |diffSave e f g j x y|≤4*d := by
  have a := unitShift e f g j x y
  have b := unitShift g j e f x y
  have c := (unitShift f e j g x y).2
  have l := (unitShift j g f e x y).2
  rw [delta_sym g e,delta_sym j f] at b
  rw [delta_sym j f] at l
  unfold diffSave save
  rw [abs_le]
  constructor <;> linarith [s.a,s.b,s.nn]

theorem gap_shift {x y u v : ℝ} (a : |x-u|≤d) (b : |y-v|≤d) :
    abs (|x-y|-|u-v|) ≤ 2*d := by
  apply (abs_abs_sub_abs_le_abs_sub ..).trans
  rw [abs_le]
  constructor <;>linarith only [abs_le.mp a,abs_le.mp b]

theorem Slide.constants (s : Slide e f g j r d) :
    |lenG e f-lenG g j|≤4*d ∧ |midG e f-midG g j|≤4*d ∧
    |leftG e f-leftG g j|≤4*d ∧ |rightG e f-rightG g j|≤4*d := by
  have t := abs_le.mp (gap_shift ((coordinates e g).1.trans s.a) ((coordinates f j).1.trans s.b))
  have z := abs_le.mp (gap_shift ((coordinates e g).2.trans s.a) ((coordinates f j).2.trans s.b))
  have a := s.a
  have b := s.b
  unfold delta at a b
  have l := abs_le.mp (gap_shift (show |e.1-g.1|≤d by linarith [abs_nonneg (e.2-g.2)])
    (show |f.1-j.1|≤d by linarith [abs_nonneg (f.2-j.2)]))
  have k := abs_le.mp (gap_shift (show |e.2-g.2|≤d by linarith [abs_nonneg (e.1-g.1)])
    (show |f.2-j.2|≤d by linarith [abs_nonneg (f.1-j.1)]))
  have h : |under e f-under g j|≤2*d := by
    unfold under
    rw [abs_le,min_def,min_def]
    split_ifs <;> constructor <;> linarith
  have h1 (i m : Edge) : leftG i m=|i.1-m.1|-under i m :=
    max_eq_right (sub_nonneg.mpr (min_le_left ..))
  have h2 (i m : Edge) : rightG i m=|i.2-m.2|-under i m :=
    max_eq_right (sub_nonneg.mpr (min_le_right ..))
  simp only [h1,h2,lenG,midG,abs_le]
  refine ⟨⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩,⟨?_,?_⟩⟩ <;>
    linarith only [t,z,l,k,abs_le.mp h,s.nn]

theorem diff_cont (e f g j : Edge) (x : ℝ) : Continuous (diffSave e f g j x) :=
  (save_cont _ _ x).sub (save_cont _ _ x)

theorem diff_sym (e f g j : Edge) (x y : ℝ) : diffSave e f g j x y=diffSave e f g j y x := by
  unfold diffSave;rw [sym_save e f,sym_save g j]

def diffRow (e f g j : Edge) (x : ℝ) := unit (diffSave e f g j x)
theorem diff_row (e f g j : Edge) (x : ℝ) : diffRow e f g j x=row e f x-row g j x :=
  intervalIntegral.integral_sub ((save_cont e f x).intervalIntegrable _ _)
    ((save_cont g j x).intervalIntegrable _ _)

theorem diff_regular (e f g j : Edge) : Continuous (diffRow e f g j) := by
  rw [show diffRow e f g j=_ from funext (diff_row e f g j)]
  exact (row_continuous _ _).sub (row_continuous _ _)

theorem Slide.rows (s : Slide e f g j r d) (x : ℝ) : |diffRow e f g j x|≤4*d := by
  have t:=iv_abs (by norm_num : (0:ℝ)≤1) (diff_cont e f g j x) (fun y _ _=>s.bound x y)
  simpa only [sub_zero,one_mul] using t

theorem slice_slide {a b c : ℝ} {F : ℝ→ℝ} (hf : Continuous F) (h : a≤b) (hr : 0≤r)
    (hd : 0≤d) (p : ∀ x, |F x|≤4*d) (m : |c|≤4*d) (q : ∀ x, a+r≤x → x≤b-r → F x=c) :
    |iv a b F-(b-a)*c| ≤ 16*r*d := by
  have t := trimmed hf (g:=fun _=>c) continuous_const h hr (by positivity : 0≤8*d)
    (le_refl (0:ℝ)) (by intro x _ _;linarith [abs_sub (F x) c,p x])
    (by intro x hx hy;rw [q x hx hy];simp)
  rw [iv_const] at t
  exact t.trans_eq (by ring)
end
end LimitPath
