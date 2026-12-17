import Layer29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

/-- Row Z of the normalized iteration, by degree in p. -/
def rowZ29_1 (w : C4) : ℂ :=
  (((((74 + (-76) * Real.sqrt 2) / 49 : ℝ) : ℂ) * w.1 +
  (((-73 + (218) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.1) +
  ((((4 + (1) * Real.sqrt 2) / 7 : ℝ) : ℂ) * w.2.2.1 +
  ((((-125 + (-404) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.2.2 +
  (((6040 + (-3397) * Real.sqrt 2) / 1029 : ℝ) : ℂ))))

theorem checkZ29_1 : Cert29 rowZ29_1 (13733/1000) (4626/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |((74 + (-76) * Real.sqrt 2) / 49 : ℝ)| ≤ 68329/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.const (show |((-73 + (218) * Real.sqrt 2) / 294 : ℝ)| ≤ 80035/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx))
      (Cert29.add (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 7 : ℝ)| ≤ 77347/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-125 + (-404) * Real.sqrt 2) / 294 : ℝ)| ≤ 236853/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((6040 + (-3397) * Real.sqrt 2) / 1029 : ℝ)| ≤ 120110/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])))))
    (by norm_num) (by norm_num)

def rowZ29_2 (w : C4) : ℂ :=
  ((((((4 + (1) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.1 * w.1 +
  ((((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.1 +
  (((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.1)) +
  ((((-16 + (-11) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  ((((5 + (122) * Real.sqrt 2) / 147 : ℝ) : ℂ) * w.1 +
  (((12 + (-11) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.1 * w.2.1))) +
  (((((-487 + (-64) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.1 +
  ((((12 + (-11) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1 +
  (((39 + (-48) * Real.sqrt 2) / 49 : ℝ) : ℂ) * w.2.2.1)) +
  ((((-108 + (-41) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  ((((-691 + (760) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.2.2 +
  (((-22212 + (14383) * Real.sqrt 2) / 4116 : ℝ) : ℂ)))))

theorem checkZ29_2 : Cert29 rowZ29_2 (32601/1000) (20253/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 8 : ℝ)| ≤ 67679/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-16 + (-11) * Real.sqrt 2) / 28 : ℝ)| ≤ 112703/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((5 + (122) * Real.sqrt 2) / 147 : ℝ)| ≤ 120773/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (-11) * Real.sqrt 2) / 168 : ℝ)| ≤ 2118/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |((-487 + (-64) * Real.sqrt 2) / 294 : ℝ)| ≤ 196433/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (-11) * Real.sqrt 2) / 168 : ℝ)| ≤ 2118/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)
      (Cert29.mul (Cert29.const (show |((39 + (-48) * Real.sqrt 2) / 49 : ℝ)| ≤ 58945/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-108 + (-41) * Real.sqrt 2) / 168 : ℝ)| ≤ 98801/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-691 + (760) * Real.sqrt 2) / 294 : ℝ)| ≤ 130547/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((-22212 + (14383) * Real.sqrt 2) / 4116 : ℝ)| ≤ 45467/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]))))))
    (by norm_num) (by norm_num)

def rowZ29_3 (w : C4) : ℂ :=
  ((((((-52 + (-13) * Real.sqrt 2) / 56 : ℝ) : ℂ) * w.1 * w.1 +
  (((-8 + (5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.1) +
  ((((16 + (11) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  ((((-25 + (-22) * Real.sqrt 2) / 98 : ℝ) : ℂ) * w.1 +
  (((0 + (5) * Real.sqrt 2) / 12 : ℝ) : ℂ) * w.2.1 * w.2.1))) +
  (((((-12 + (-3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.1 * w.2.2.2 +
  ((((17 + (111) * Real.sqrt 2) / 147 : ℝ) : ℂ) * w.2.1 +
  (((60 + (29) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1)) +
  ((((-12 + (-3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.2.1 * w.2.2.2 +
  ((((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  (((181 + (-170) * Real.sqrt 2) / 98 : ℝ) : ℂ) * w.2.2.2))))

theorem checkZ29_3 : Cert29 rowZ29_3 (33083/1000) (32801/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-52 + (-13) * Real.sqrt 2) / 56 : ℝ)| ≤ 125689/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-8 + (5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((16 + (11) * Real.sqrt 2) / 14 : ℝ)| ≤ 225404/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-25 + (-22) * Real.sqrt 2) / 98 : ℝ)| ≤ 57259/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (5) * Real.sqrt 2) / 12 : ℝ)| ≤ 58927/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-12 + (-3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((17 + (111) * Real.sqrt 2) / 147 : ℝ)| ≤ 118354/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((60 + (29) * Real.sqrt 2) / 168 : ℝ)| ≤ 60128/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-12 + (-3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((181 + (-170) * Real.sqrt 2) / 98 : ℝ)| ≤ 60630/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)))))
    (by norm_num) (by norm_num)

def rowZ29_4 (w : C4) : ℂ :=
  (((((76 + (19) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.1 * w.1 +
  (((-16 + (-11) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.2) +
  ((((-9 + (-11) * Real.sqrt 2) / 42 : ℝ) : ℂ) * w.2.1 * w.2.1 +
  ((((12 + (3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.1 * w.2.2.2 +
  (((-8 + (5) * Real.sqrt 2) / 56 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2)))

theorem checkZ29_4 : Cert29 rowZ29_4 (17007/1000) (16293/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((76 + (19) * Real.sqrt 2) / 168 : ℝ)| ≤ 61234/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-16 + (-11) * Real.sqrt 2) / 28 : ℝ)| ≤ 112703/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-9 + (-11) * Real.sqrt 2) / 42 : ℝ)| ≤ 58469/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vz)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-8 + (5) * Real.sqrt 2) / 56 : ℝ)| ≤ 1660/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz))))
    (by norm_num) (by norm_num)

def tailZ29 (p : ℂ) (w : C4) :=
  rowZ29_1 w + p * (rowZ29_2 w + p * (rowZ29_3 w + p * rowZ29_4 w))

theorem tail_boundZ29 : Layer29 tailZ29 (37/2) (31/4) := by
  exact Layer29.weaken (Layer29.step checkZ29_1 (Layer29.step checkZ29_2
    (Layer29.step checkZ29_3 (Layer29.start checkZ29_4)))) (by norm_num) (by norm_num)

def rowZ29 (p : ℂ) (w : C4) := (cz : ℂ) + p * tailZ29 p w

theorem boundZ29 : Layer29 rowZ29 4 (7781/8000) := by
  have h : |cz| ≤ 1604/1000 := by
    unfold cz; rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]
  exact Layer29.weaken (Layer29.step (Cert29.const h) tail_boundZ29)
    (by norm_num) (by norm_num)

#print axioms boundZ29
end
end LimitPath
