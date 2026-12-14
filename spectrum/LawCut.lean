import LawInterval
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
namespace PathLaw

/-- Doubled phase, so F(t) = b + s*t. -/
def gradient (r : Branch) := readQ r.slope / 2
def offset (r : Branch) := readQ r.intercept
theorem F_linear (r : Branch) (t : ℝ) :
    F r t = offset r + gradient r * t := by unfold F gradient offset;ring

/-- Integral length of a clipped affine sublevel window, in doubled phase. -/
def cut (a b s c : ℝ) : ℝ :=
  if 0<s then max 0 (min b (c/s)-a)
  else if s<0 then max 0 (b-max a (c/s))
  else if 0<c then max 0 (b-a) else 0

def low (a _b s c : ℝ) := if s<0 then max a (c/s) else a
def high (a b s c : ℝ) := if 0<s then min b (c/s)
  else if s<0 ∨ 0<c then b else a

theorem cut_eq (a b s c : ℝ) :
    cut a b s c = max 0 (high a b s c-low a b s c) := by
  rcases lt_trichotomy 0 s with h|h|h
  · simp [cut,high,low,h,not_lt.mpr h.le]
  · subst s;by_cases v : 0<c <;> simp [cut,high,low,v]
  · simp [cut,high,low,h,not_lt.mpr h.le]

theorem cut_inside {a b s c t : ℝ}
    (l : low a b s c ≤ t) (h : t < high a b s c) :
    a≤t ∧ t<b ∧ s*t≤c := by
  unfold low at l
  unfold high at h
  rcases lt_trichotomy 0 s with hs|hs|hs
  · rw [if_neg (not_lt.mpr hs.le)] at l
    rw [if_pos hs] at h
    exact ⟨l,(lt_min_iff.mp h).1,by
      have x := (lt_div_iff₀ hs).mp (lt_min_iff.mp h).2
      linarith⟩
  · subst s
    simp only [lt_self_iff_false,↓reduceIte,false_or] at l h
    split at h
    · exact ⟨l,h,by linarith⟩
    · linarith
  · rw [if_pos hs] at l
    rw [if_neg (not_lt.mpr hs.le),if_pos (Or.inl hs)] at h
    exact ⟨(max_le_iff.mp l).1,h,by
      have x := (div_le_iff_of_neg hs).mp (max_le_iff.mp l).2
      linarith⟩

theorem complement (a b s c : ℝ) (hab : a≤b) (reg : s≠0 ∨ c≠0) :
    cut a b s c + cut a b (-s) (-c) = b-a := by
  rcases lt_trichotomy 0 s with h|h|h
  · have hv : -s<0 := by linarith
    simp only [cut,if_pos h,if_neg (not_lt.mpr hv.le),if_pos hv,neg_div_neg_eq]
    rcases le_total (c/s) a with l|l
    · rw [min_eq_right (l.trans hab),max_eq_left l,max_eq_left (by linarith),max_eq_right (by linarith)]
      ring
    rcases le_total b (c/s) with u|u
    · rw [min_eq_left u,max_eq_right l,max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    rw [min_eq_right u,max_eq_right l,max_eq_right (by linarith),max_eq_right (by linarith)]
    ring
  · subst s
    have h := reg.resolve_left (not_not.mpr rfl)
    rcases lt_or_gt_of_ne h with d|d
    · simp [cut,not_lt.mpr d.le,show 0 < -c by linarith,max_eq_right (sub_nonneg.mpr hab)]
    · simp [cut,d,not_lt.mpr d.le,max_eq_right (sub_nonneg.mpr hab)]
  · have hv : 0 < -s := by linarith
    simp only [cut,if_neg (not_lt.mpr h.le),if_pos h,if_pos hv,neg_div_neg_eq]
    rcases le_total (c/s) a with l|l
    · rw [min_eq_right (l.trans hab),max_eq_left l,max_eq_right (by linarith),max_eq_left (by linarith)]
      ring
    rcases le_total b (c/s) with u|u
    · rw [min_eq_left u,max_eq_right l,max_eq_left (by linarith),max_eq_right (by linarith)]
      ring
    rw [min_eq_right u,max_eq_right l,max_eq_right (by linarith),max_eq_right (by linarith)]
    ring

def mass (r : Branch) (dir y e : ℝ) :=
  cut (L r+e) (H r-e) (dir*gradient r) (dir*(y-offset r)-e) / 2

def regular (r : Branch) (y : ℝ) := gradient r≠0 ∨ y≠offset r
theorem continuous_mass (r : Branch) (dir y : ℝ) (hd : dir≠0) (reg : regular r y) :
    ContinuousAt (mass r dir y) 0 := by
  unfold mass cut
  split
  · fun_prop
  split
  · fun_prop
  rename_i a b
  have h : gradient r=0 := (mul_eq_zero.mp (le_antisymm (le_of_not_gt a) (le_of_not_gt b))).resolve_left hd
  have v := mul_ne_zero hd (sub_ne_zero.mpr (reg.resolve_left (not_not.mpr h)))
  have f : ContinuousAt (fun e : ℝ => dir*(y-offset r)-e) 0 := by fun_prop
  rcases lt_or_gt_of_ne v with d|d
  · apply (continuousAt_const (y:=(0:ℝ)/2)).congr
    filter_upwards [f.eventually_lt_const (by simpa using d : dir*(y-offset r)-0<0)] with e he
    simp [not_lt.mpr he.le]
  · have hq : ContinuousAt (fun e : ℝ => max 0 (H r-e-(L r+e))/2) 0 := by fun_prop
    apply hq.congr
    filter_upwards [f.eventually_const_lt (by simpa using d : 0<dir*(y-offset r)-0)] with e he
    rw [if_pos he]

end PathLaw
