import Shape17
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c x y z t p r : ℝ} {u v : Trio}

/-- One spoke and two spokes of an outer star. The second polynomial
continues one ordering across the point where its two leaves meet. -/
def J23 (a x : ℝ) := tails17 a + gap17 (x-a) + tails17 (1-x)
def F23 (a x y : ℝ) := tails17 a + gap17 (x-a) + gap17 (y-x) + tails17 (1-y)
def H23 (a x y : ℝ) := F23 a (min x y) (max x y)

theorem gap_rise23 (l : 0≤x) (g : x≤y) (r : y≤1) :
    0≤gap17 y-gap17 x ∧ gap17 y-gap17 x≤(y-x)/3 := by
  have n : 0≤2*(x+y)-(x^2+x*y+y^2):=by
    linarith only [mul_nonneg l (show 0≤1-x by linarith),
      mul_nonneg (l.trans g) (sub_nonneg.mpr r),sq_nonneg (x-y),l,g]
  have m : 0≤4-6*(x+y)+3*(x^2+x*y+y^2):=by
    linarith only [sq_nonneg (3*(x+y)-4),sq_nonneg (x-y)]
  unfold gap17
  constructor <;> linarith only [mul_nonneg (sub_nonneg.mpr g) n,mul_nonneg (sub_nonneg.mpr g) m]

theorem tail_rise23 (l : 0≤x) (g : x≤y) (r : y≤1) :
    tails17 x≤tails17 y := by
  have n : 0≤3*(x+y)-2*(x^2+x*y+y^2):=by
    linarith only [mul_nonneg l (show 0≤1-x by linarith),
      mul_nonneg (l.trans g) (sub_nonneg.mpr r),sq_nonneg (x-y)]
  unfold tails17
  linarith only [mul_nonneg (sub_nonneg.mpr g) n]

theorem free23 (l : 0≤a) (e : a≤x) (r : x≤1) (j : J23 a x≤21623/10^5) :
    3/10≤x-a ∧ x≤49/50 := by
  have c : 0≤tails17 (1-x) := by
    have h:=tail_rise23 (x:=0) (y:=1-x) le_rfl (by linarith) (by linarith)
    simpa [tails17] using h
  unfold J23 at j
  constructor
  · by_contra! d
    unfold tails17 gap17 at j
    have m:=mul_nonneg (show 0≤x-a by linarith) (sq_nonneg (a+x-1))
    have n:=mul_nonneg (show 0≤3/10-(x-a) by linarith)
      (show 0≤1/2-((x-a)+3/10)/2+((x-a)^2+(x-a)*(3/10)+(3/10)^2)/12 by
        linarith only [e,d,sq_nonneg (x-a)])
    linarith only [j,m,n]
  · have t:= (gap_rise23 (x:=x-a) (y:=1-a) (by linarith) (by linarith) (by linarith)).2
    have k : 17/75≤tails17 a+gap17 (1-a) := by
      unfold tails17 gap17
      linarith only [mul_nonneg (show 0≤7-5*a by linarith) (sq_nonneg (5*a-1))]
    linarith only [k,c,t,j]

theorem F_order23 (l : 0≤a) (e : a≤x) (g : x≤y) (r : y≤1) :
    F23 a x y≤F23 a y x := by
  have h:=(gap_rise23 (x:=x-a) (y:=y-a) (by linarith) (by linarith) (by linarith)).1
  have k:=tail_rise23 (x:=1-y) (y:=1-x) (by linarith) (by linarith) (by linarith)
  have d : gap17 (y-x)≤gap17 (x-y) := by
    unfold gap17
    linarith only [pow_nonneg (sub_nonneg.mpr g) 3]
  unfold F23
  linarith only [h,k,d]

theorem H_le23 (l : 0≤a) (e : a≤x) (r : x≤1) (g : a≤y) (w : y≤1) :
    H23 a x y≤F23 a x y ∧ H23 a x y≤F23 a y x := by
  unfold H23
  rcases le_total x y with q|q
  · rw [min_eq_left q,max_eq_right q]
    exact ⟨le_rfl,F_order23 l e q w⟩
  · rw [min_eq_right q,max_eq_left q]
    exact ⟨F_order23 l g q r,le_rfl⟩

theorem H_avg23 (l : 0≤a) (e : a≤x-t) (r : x+t≤1) (g : a≤y) (w : y≤1) (z : 0≤t) :
    H23 a (x-t) y+H23 a (x+t) y≤2*H23 a x y+3*t^2 := by
  obtain ⟨m,n⟩:=H_le23 l e (by linarith) g w
  obtain ⟨i,j⟩:=H_le23 l (by linarith : a≤x+t) r g w
  rcases le_total x y with q|q
  · rw [show H23 a x y=F23 a x y by unfold H23;rw [min_eq_left q,max_eq_right q]]
    have b : F23 a (x-t) y+F23 a (x+t) y≤2*F23 a x y+3*t^2 := by
      unfold F23 gap17
      linarith only [mul_nonneg (show 0≤1+3/2*(y-a) by linarith) (sq_nonneg t)]
    linarith only [m,i,b]
  · rw [show H23 a x y=F23 a y x by unfold H23;rw [min_eq_right q,max_eq_left q]]
    have b : F23 a y (x-t)+F23 a y (x+t)≤2*F23 a y x+3*t^2 := by
      unfold F23 gap17 tails17
      linarith only [mul_nonneg (show 0≤3/2*(x-y)+4*(1-x) by linarith) (sq_nonneg t)]
    linarith only [n,j,b]

theorem J_avg23 (e : a≤x) (r : x≤1) :
    J23 a (x-t)+J23 a (x+t)≤2*J23 a x+3*t^2 := by
  unfold J23 gap17 tails17
  linarith only [mul_nonneg (show 0≤3/2*(x-a)+4*(1-x) by linarith) (sq_nonneg t)]

theorem split_pair23 (l : 0≤a) (e : 3/10≤x-a) (r : x≤1) (z : 0≤t) :
    H23 a (x-t) (x+t)≤J23 a x-23/100*t+4*t^2 := by
  have u : x-t≤x+t:=by linarith
  unfold H23
  rw [min_eq_left u,max_eq_right u]
  have k : 23/100≤(x-a)-3/4*(x-a)^2 := by
    linarith only [mul_nonneg (show 0≤x-a-3/10 by linarith) (show 0≤1-(x-a) by linarith),e]
  unfold F23 J23 gap17 tails17
  linarith only [mul_le_mul_of_nonneg_right k z,
    mul_nonneg (mul_nonneg (show 0≤x by linarith) (sub_nonneg.mpr r)) z,
    mul_nonneg (show 0≤1/2+3/4*(x-a)+2*(1-x) by linarith) (sq_nonneg t),pow_nonneg z 3]

#print axioms free23
#print axioms H_avg23
#print axioms split_pair23
end
end LimitPath
