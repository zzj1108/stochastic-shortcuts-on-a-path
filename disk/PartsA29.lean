import Layer29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

/-- Row A of the normalized iteration, by degree in p. -/
def rowA29_1 (w : C4) : ℂ :=
  ((((1 / 1 : ℝ) : ℂ) * w.1 +
  (((29 + (-12) * Real.sqrt 2) / 42 : ℝ) : ℂ) * w.2.1) +
  ((((-29 + (12) * Real.sqrt 2) / 42 : ℝ) : ℂ) * w.2.2.2 +
  (((-612 + (463) * Real.sqrt 2) / 294 : ℝ) : ℂ)))

theorem checkA29_1 : Cert29 rowA29_1 (2865/1000) (1573/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |(1 / 1 : ℝ)| ≤ 100001/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.const (show |((29 + (-12) * Real.sqrt 2) / 42 : ℝ)| ≤ 28643/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx))
      (Cert29.add (Cert29.mul (Cert29.const (show |((-29 + (12) * Real.sqrt 2) / 42 : ℝ)| ≤ 28643/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((-612 + (463) * Real.sqrt 2) / 294 : ℝ)| ≤ 14553/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]))))
    (by norm_num) (by norm_num)

def rowA29_2 (w : C4) : ℂ :=
  ((((((4 + (3) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.1 * w.1 +
  (((0 + (1) * Real.sqrt 2) / 4 : ℝ) : ℂ) * w.1 * w.2.1) +
  ((((0 + (1) * Real.sqrt 2) / 4 : ℝ) : ℂ) * w.1 * w.2.2.1 +
  ((((0 + (1) * Real.sqrt 2) / 4 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  (((-40 + (18) * Real.sqrt 2) / 21 : ℝ) : ℂ) * w.1))) +
  (((((-4 + (-1) * Real.sqrt 2) / 24 : ℝ) : ℂ) * w.2.1 * w.2.1 +
  ((((71 + (-54) * Real.sqrt 2) / 42 : ℝ) : ℂ) * w.2.1 +
  (((-4 + (-1) * Real.sqrt 2) / 24 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1)) +
  ((((-4 + (-1) * Real.sqrt 2) / 24 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  ((((87 + (-50) * Real.sqrt 2) / 42 : ℝ) : ℂ) * w.2.2.2 +
  (((-508 + (335) * Real.sqrt 2) / 588 : ℝ) : ℂ)))))

theorem checkA29_2 : Cert29 rowA29_2 (10802/1000) (9964/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (3) * Real.sqrt 2) / 8 : ℝ)| ≤ 103035/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (1) * Real.sqrt 2) / 4 : ℝ)| ≤ 35357/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vx))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (1) * Real.sqrt 2) / 4 : ℝ)| ≤ 35357/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (1) * Real.sqrt 2) / 4 : ℝ)| ≤ 35357/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((-40 + (18) * Real.sqrt 2) / 21 : ℝ)| ≤ 69259/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-4 + (-1) * Real.sqrt 2) / 24 : ℝ)| ≤ 22561/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx)
      (Cert29.add (Cert29.mul (Cert29.const (show |((71 + (-54) * Real.sqrt 2) / 42 : ℝ)| ≤ 12781/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-4 + (-1) * Real.sqrt 2) / 24 : ℝ)| ≤ 22561/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-4 + (-1) * Real.sqrt 2) / 24 : ℝ)| ≤ 22561/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((87 + (-50) * Real.sqrt 2) / 42 : ℝ)| ≤ 38786/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((-508 + (335) * Real.sqrt 2) / 588 : ℝ)| ≤ 5824/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]))))))
    (by norm_num) (by norm_num)

def rowA29_3 (w : C4) : ℂ :=
  ((((((-4 + (-3) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.1 * w.1 +
  (((0 + (-1) * Real.sqrt 2) / 4 : ℝ) : ℂ) * w.1 * w.2.2.1) +
  ((((0 + (-1) * Real.sqrt 2) / 2 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  (((11 + (-6) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.1)) +
  (((((2 + (-1) * Real.sqrt 2) / 6 : ℝ) : ℂ) * w.2.1 * w.2.1 +
  (((-23 + (17) * Real.sqrt 2) / 21 : ℝ) : ℂ) * w.2.1) +
  ((((4 + (1) * Real.sqrt 2) / 24 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1 +
  ((((0 + (1) * Real.sqrt 2) / 4 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  (((-11 + (6) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.2.2))))

theorem checkA29_3 : Cert29 rowA29_3 (11484/1000) (10383/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-4 + (-3) * Real.sqrt 2) / 8 : ℝ)| ≤ 103035/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (-1) * Real.sqrt 2) / 4 : ℝ)| ≤ 35357/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (-1) * Real.sqrt 2) / 2 : ℝ)| ≤ 70712/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((11 + (-6) * Real.sqrt 2) / 14 : ℝ)| ≤ 17964/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((2 + (-1) * Real.sqrt 2) / 6 : ℝ)| ≤ 9765/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx)
      (Cert29.mul (Cert29.const (show |((-23 + (17) * Real.sqrt 2) / 21 : ℝ)| ≤ 4962/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 24 : ℝ)| ≤ 22561/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (1) * Real.sqrt 2) / 4 : ℝ)| ≤ 35357/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((-11 + (6) * Real.sqrt 2) / 14 : ℝ)| ≤ 17964/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)))))
    (by norm_num) (by norm_num)

def rowA29_4 (w : C4) : ℂ :=
  (((((4 + (3) * Real.sqrt 2) / 24 : ℝ) : ℂ) * w.1 * w.1 +
  (((0 + (1) * Real.sqrt 2) / 4 : ℝ) : ℂ) * w.1 * w.2.2.2) +
  ((((-2 + (1) * Real.sqrt 2) / 12 : ℝ) : ℂ) * w.2.1 * w.2.1 +
  (((0 + (-1) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2))

theorem checkA29_4 : Cert29 rowA29_4 (4782/1000) (4065/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (3) * Real.sqrt 2) / 24 : ℝ)| ≤ 34346/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (1) * Real.sqrt 2) / 4 : ℝ)| ≤ 35357/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-2 + (1) * Real.sqrt 2) / 12 : ℝ)| ≤ 4883/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (-1) * Real.sqrt 2) / 8 : ℝ)| ≤ 17679/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)))
    (by norm_num) (by norm_num)

def tailA29 (p : ℂ) (w : C4) :=
  rowA29_1 w + p * (rowA29_2 w + p * (rowA29_3 w + p * rowA29_4 w))

theorem tail_boundA29 : Layer29 tailA29 (9/2) (31/4) := by
  exact Layer29.weaken (Layer29.step checkA29_1 (Layer29.step checkA29_2
    (Layer29.step checkA29_3 (Layer29.start checkA29_4)))) (by norm_num) (by norm_num)

def rowA29 (p : ℂ) (w : C4) := (ca : ℂ) + p * tailA29 p w

theorem boundA29 : Layer29 rowA29 1 (7781/8000) := by
  have h : |ca| ≤ 175/1000 := by
    unfold ca; rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]
  exact Layer29.weaken (Layer29.step (Cert29.const h) tail_boundA29)
    (by norm_num) (by norm_num)

#print axioms boundA29
end
end LimitPath
