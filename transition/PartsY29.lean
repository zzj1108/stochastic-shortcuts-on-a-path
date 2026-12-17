import Layer29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

/-- Row Y of the normalized iteration, by degree in p. -/
def rowY29_1 (w : C4) : ℂ :=
  (((((-73 + (218) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.1 +
  (((-1 + (-2) * Real.sqrt 2) / 7 : ℝ) : ℂ) * w.2.2.1) +
  ((((409 + (-134) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.2.2 +
  (((6764 + (-4763) * Real.sqrt 2) / 2058 : ℝ) : ℂ)))

theorem checkY29_1 : Cert29 rowY29_1 (5148/1000) (2094/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |((-73 + (218) * Real.sqrt 2) / 294 : ℝ)| ≤ 80035/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.mul (Cert29.const (show |((-1 + (-2) * Real.sqrt 2) / 7 : ℝ)| ≤ 54693/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy))
      (Cert29.add (Cert29.mul (Cert29.const (show |((409 + (-134) * Real.sqrt 2) / 294 : ℝ)| ≤ 74660/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((6764 + (-4763) * Real.sqrt 2) / 2058 : ℝ)| ≤ 1367/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]))))
    (by norm_num) (by norm_num)

def rowY29_2 (w : C4) : ℂ :=
  ((((((4 + (1) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.1 * w.1 +
  ((((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.1 +
  (((-16 + (-11) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.1)) +
  ((((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  ((((344 + (-250) * Real.sqrt 2) / 147 : ℝ) : ℂ) * w.1 +
  (((12 + (-11) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.1 * w.2.1))) +
  (((((-79 + (38) * Real.sqrt 2) / 42 : ℝ) : ℂ) * w.2.1 +
  ((((-108 + (-41) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1 +
  (((-78 + (96) * Real.sqrt 2) / 49 : ℝ) : ℂ) * w.2.2.1)) +
  ((((12 + (-11) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  ((((-601 + (310) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.2.2 +
  (((5220 + (-3707) * Real.sqrt 2) / 4116 : ℝ) : ℂ)))))

theorem checkY29_2 : Cert29 rowY29_2 (8080/1000) (8502/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 8 : ℝ)| ≤ 67679/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-16 + (-11) * Real.sqrt 2) / 28 : ℝ)| ≤ 112703/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((344 + (-250) * Real.sqrt 2) / 147 : ℝ)| ≤ 6500/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (-11) * Real.sqrt 2) / 168 : ℝ)| ≤ 2118/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |((-79 + (38) * Real.sqrt 2) / 42 : ℝ)| ≤ 60144/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-108 + (-41) * Real.sqrt 2) / 168 : ℝ)| ≤ 98801/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)
      (Cert29.mul (Cert29.const (show |((-78 + (96) * Real.sqrt 2) / 49 : ℝ)| ≤ 117888/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (-11) * Real.sqrt 2) / 168 : ℝ)| ≤ 2118/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-601 + (310) * Real.sqrt 2) / 294 : ℝ)| ≤ 55306/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((5220 + (-3707) * Real.sqrt 2) / 4116 : ℝ)| ≤ 548/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]))))))
    (by norm_num) (by norm_num)

def rowY29_3 (w : C4) : ℂ :=
  ((((((-4 + (-1) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.1 * w.1 +
  (((16 + (11) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.1) +
  ((((-8 + (5) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  ((((-103 + (74) * Real.sqrt 2) / 98 : ℝ) : ℂ) * w.1 +
  (((0 + (5) * Real.sqrt 2) / 12 : ℝ) : ℂ) * w.2.1 * w.2.1))) +
  (((((-12 + (-3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.1 * w.2.2.1 +
  ((((251 + (-177) * Real.sqrt 2) / 147 : ℝ) : ℂ) * w.2.1 +
  (((108 + (41) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1)) +
  ((((12 + (3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.2.1 * w.2.2.2 +
  ((((-1 + (-2) * Real.sqrt 2) / 7 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  (((103 + (-74) * Real.sqrt 2) / 98 : ℝ) : ℂ) * w.2.2.2))))

theorem checkY29_3 : Cert29 rowY29_3 (21221/1000) (21969/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-4 + (-1) * Real.sqrt 2) / 8 : ℝ)| ≤ 67679/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((16 + (11) * Real.sqrt 2) / 28 : ℝ)| ≤ 112703/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-8 + (5) * Real.sqrt 2) / 14 : ℝ)| ≤ 6637/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-103 + (74) * Real.sqrt 2) / 98 : ℝ)| ≤ 1687/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((0 + (5) * Real.sqrt 2) / 12 : ℝ)| ≤ 58927/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-12 + (-3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.const (show |((251 + (-177) * Real.sqrt 2) / 147 : ℝ)| ≤ 467/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((108 + (41) * Real.sqrt 2) / 168 : ℝ)| ≤ 98801/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-1 + (-2) * Real.sqrt 2) / 7 : ℝ)| ≤ 54693/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((103 + (-74) * Real.sqrt 2) / 98 : ℝ)| ≤ 1687/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)))))
    (by norm_num) (by norm_num)

def rowY29_4 (w : C4) : ℂ :=
  (((((4 + (1) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.1 * w.1 +
  (((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.2) +
  ((((18 + (-13) * Real.sqrt 2) / 84 : ℝ) : ℂ) * w.2.1 * w.2.1 +
  (((-8 + (5) * Real.sqrt 2) / 56 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2))

theorem checkY29_4 : Cert29 rowY29_4 (449/1000) (382/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 168 : ℝ)| ≤ 3224/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((18 + (-13) * Real.sqrt 2) / 84 : ℝ)| ≤ 460/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-8 + (5) * Real.sqrt 2) / 56 : ℝ)| ≤ 1660/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)))
    (by norm_num) (by norm_num)

def tailY29 (p : ℂ) (w : C4) :=
  rowY29_1 w + p * (rowY29_2 w + p * (rowY29_3 w + p * rowY29_4 w))

theorem tail_boundY29 : Layer29 tailY29 (13/2) (31/4) := by
  exact Layer29.weaken (Layer29.step checkY29_1 (Layer29.step checkY29_2
    (Layer29.step checkY29_3 (Layer29.start checkY29_4)))) (by norm_num) (by norm_num)

def rowY29 (p : ℂ) (w : C4) := (cy : ℂ) + p * tailY29 p w

theorem boundY29 : Layer29 rowY29 1 (7781/8000) := by
  have h : |cy| ≤ 17/1000 := by
    unfold cy; rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]
  exact Layer29.weaken (Layer29.step (Cert29.const h) tail_boundY29)
    (by norm_num) (by norm_num)

#print axioms boundY29
end
end LimitPath
