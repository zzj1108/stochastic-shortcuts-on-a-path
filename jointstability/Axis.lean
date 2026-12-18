import Coeffs
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace LimitPath
noncomputable section
abbrev Vec3 := Fin 3 → ℝ
def axis (h x y z : ℝ) := x^2+y^2+z^2-h*(|x-y|+|x-z|+|y-z|)+2*h^2
def err (h : ℝ) (f : Vec3) := axis h (f 0) (f 1) (f 2)
def Order3 (i j k : Fin 3) := i≠j ∧ i≠k ∧ j≠k
def Fits (h d : ℝ) (x y z : ℝ) := |x+h|≤d ∧ |y|≤d ∧ |z-h|≤d
variable {h x y z d : ℝ}

theorem sorted_axis (h : ℝ) (a : x≤y) (b : y≤z) :
    axis h x y z=(x+h)^2+y^2+(z-h)^2 := by
  unfold axis
  rw [abs_of_nonpos (sub_nonpos.mpr a),abs_of_nonpos (sub_nonpos.mpr (a.trans b)),
    abs_of_nonpos (sub_nonpos.mpr b)];ring

theorem axis12 (h x y z : ℝ) : axis h x y z=axis h y x z := by
  unfold axis;rw [abs_sub_comm x y];ring
theorem axis23 (h x y z : ℝ) : axis h x y z=axis h x z y := by
  unfold axis;rw [abs_sub_comm y z];ring
theorem axis13 (h x y z : ℝ) : axis h x y z=axis h z y x := by
  rw [axis12,axis23 h y x z,axis12 h y z x]

theorem sort_error (h : ℝ) (f : Vec3) :
    ∃ i j k, Order3 i j k ∧ f i ≤ f j ∧ f j ≤ f k ∧ err h f=(f i+h)^2+(f j)^2+(f k-h)^2 := by
  unfold err
  rcases le_total (f 0) (f 1) with a|a
  · rcases le_total (f 1) (f 2) with b|b
    · exact ⟨0,1,2,by unfold Order3; decide,a,b,sorted_axis h a b⟩
    rcases le_total (f 0) (f 2) with c|c
    · exact ⟨0,2,1,by unfold Order3; decide,c,b,(axis23 ..).trans (sorted_axis h c b)⟩
    · exact ⟨2,0,1,by unfold Order3; decide,c,a,(axis23 ..).trans ((axis12 ..).trans (sorted_axis h c a))⟩
  · rcases le_total (f 2) (f 1) with b|b
    · exact ⟨2,1,0,by unfold Order3; decide,b,a,(axis13 ..).trans (sorted_axis h b a)⟩
    rcases le_total (f 0) (f 2) with c|c
    · exact ⟨1,0,2,by unfold Order3; decide,a,c,(axis12 ..).trans (sorted_axis h a c)⟩
    · exact ⟨1,2,0,by unfold Order3; decide,b,c,(axis12 ..).trans ((axis23 ..).trans (sorted_axis h b c))⟩

theorem err_nn (h : ℝ) (f : Vec3) : 0≤err h f := by
  obtain ⟨i,j,k,_,_,_,a⟩:=sort_error h f
  rw [a];positivity

theorem sq_to_abs (hd : 0≤d) (t : x^2≤d^2) : |x|≤d := by
  nlinarith [sq_abs x,abs_nonneg x]

theorem err_fit (f : Vec3) (hd : 0≤d) (t : err h f≤d^2) :
    ∃ i j k, Order3 i j k ∧ f i ≤ f j ∧ f j ≤ f k ∧ Fits h d (f i) (f j) (f k) := by
  obtain ⟨i,j,k,hk,s1,s2,e⟩:=sort_error h f
  rw [e] at t
  exact ⟨i,j,k,hk,s1,s2,sq_to_abs hd (by linarith [sq_nonneg (f j),sq_nonneg (f k-h)]),
    sq_to_abs hd (by linarith [sq_nonneg (f i+h),sq_nonneg (f k-h)]),
    sq_to_abs hd (by linarith [sq_nonneg (f i+h),sq_nonneg (f j)])⟩

theorem cover3 (i j k l : Fin 3) (p : Order3 i j k) : l=i ∨ l=j ∨ l=k := by
  unfold Order3 at p;omega

theorem err_sup (f : Vec3) (hh : 0≤h) (hd : 0≤d) (t : err h f≤d^2) (l : Fin 3) :
    |f l|≤h+d := by
  obtain ⟨i,j,k,hk,_,_,a,b,c⟩:=err_fit f hd t
  have x:=abs_le.mp a
  have y:=abs_le.mp b
  have z:=abs_le.mp c
  rcases cover3 i j k l hk with rfl|rfl|rfl <;> rw [abs_le] <;> constructor <;> linarith

theorem axis_zero (hh : 0≤h) : axis h (-h) 0 h=0 := by
  rw [sorted_axis h (neg_nonpos.mpr hh) hh];ring
#print axioms sort_error
end
end LimitPath
