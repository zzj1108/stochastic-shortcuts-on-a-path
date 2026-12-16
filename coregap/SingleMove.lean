import Moves
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace LimitPath
noncomputable section
variable {a b c e x y p d : ℝ} {i j : Edge}

theorem mul_diff (a b c e : ℝ) : |a*b-c*e| ≤ |a| *|b-e|+|a-c| *|e| := by
  rw [show a*b-c*e=a*(b-e)+(a-c)*e by ring]
  simpa only [abs_mul] using abs_add_le (a*(b-e)) ((a-c)*e)

theorem sq_shift (u : |a|≤4*p) (v : |b|≤4*p) (z : |a-b|≤d) :
    |a^2-b^2|≤8*p*d := by
  have t:=mul_diff a a b b
  rw [← sq,← sq] at t
  linarith only [t,mul_le_mul u z (abs_nonneg _) ((abs_nonneg _).trans u),
    mul_le_mul z v (abs_nonneg _) ((abs_nonneg _).trans z)]

theorem cube_shift (u : |a|≤4*p) (_v : |b|≤4*p) (z : |a-b|≤d)
    (h : |x|≤4*p) (k : |y|≤4*p) (w : |x-y|≤d) :
    |a*x^2-b*y^2|≤48*p^2*d := by
  have t:=mul_diff a (x^2) b (y^2)
  have j : |y^2|≤(4*p)^2 := by
    rw [abs_of_nonneg (sq_nonneg y)]
    nlinarith only [k,sq_abs y,abs_nonneg y]
  linarith only [t,mul_le_mul u (sq_shift h k w) (abs_nonneg _) ((abs_nonneg _).trans u),
    mul_le_mul z j (abs_nonneg _) ((abs_nonneg _).trans z)]

theorem one_slide (hp : SmallP p) (hi : valid i) (hj : valid j)
    (h : radius i≤4*p) (k : radius j≤4*p) (w : delta i j≤d) :
    |p*(1-p)*(single i-single j)-p*(quadCost i-quadCost j)| ≤ 50*p^3*d := by
  rw [rad_eq] at h k
  obtain ⟨a,x⟩:=max_le_iff.mp h
  obtain ⟨b,y⟩:=max_le_iff.mp k
  have u:= (coordinates i j).1.trans w
  have v:= (coordinates i j).2.trans w
  have i1:=sq_shift a b u
  have i2:=sq_shift x y v
  have q : |quadCost i-quadCost j| ≤ 16*p*d := by
    have scaled (t : ℝ) (g : 1/4≤t) (l : t≤1) (r s : ℝ) (e : |r-s|≤8*p*d) :
        |t*r-t*s|≤8*p*d := by
      rw [← mul_sub,abs_mul,abs_of_nonneg (by linarith : 0≤t)]
      exact (mul_le_of_le_one_left (abs_nonneg _) l).trans e
    have m:=scaled aa param.1 param.2.1 _ _ i1
    have n:=scaled bb param.2.2.1 param.2.2.2.1 _ _ i2
    unfold quadCost
    rw [abs_le];constructor <;> linarith only [abs_le.mp m,abs_le.mp n]
  have f:=cube_shift a b u a b u
  rw [show dt i * dt i ^ 2=dt i ^ 3 by ring,show dt j * dt j ^ 2=dt j ^ 3 by ring] at f
  have t:=cube_shift a b u x y v
  have m:=hp.1
  have n : 0≤1-p := by linarith [hp.2]
  have l : 0≤d := (delta_nn i j).trans w
  have s : 0≤p*(1-p) := by positivity
  have m1:=mul_le_mul_of_nonneg_left (abs_le.mp q).1 (sq_nonneg p)
  have m2:=mul_le_mul_of_nonneg_left (abs_le.mp q).2 (sq_nonneg p)
  have m3:=mul_le_mul_of_nonneg_left (abs_le.mp f).1 s
  have m4:=mul_le_mul_of_nonneg_left (abs_le.mp f).2 s
  have m5:=mul_le_mul_of_nonneg_left (abs_le.mp t).1 s
  have m6:=mul_le_mul_of_nonneg_left (abs_le.mp t).2 s
  have z:=congrArg (fun r=>p*(1-p)*r) (single_dev hi)
  have r:=congrArg (fun r=>p*(1-p)*r) (single_dev hj)
  dsimp only at z r
  rw [abs_le]
  constructor <;> linarith only [z,r,m1,m2,m3,m4,m5,m6,
    show 0≤p^3*d by positivity,show 0≤p^4*d by positivity]
#print axioms one_slide
end
end LimitPath
