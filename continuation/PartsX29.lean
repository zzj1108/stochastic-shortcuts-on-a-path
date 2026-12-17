import Layer29
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace LimitPath
noncomputable section
open Filter Topology

/-- Row X of the normalized iteration, by degree in p. -/
def rowX29_1 (w : C4) : ℂ :=
  (((((-74 + (76) * Real.sqrt 2) / 49 : ℝ) : ℂ) * w.1 +
  (((41 + (236) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.1) +
  ((((4 + (1) * Real.sqrt 2) / 7 : ℝ) : ℂ) * w.2.2.1 +
  ((((409 + (-134) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.2.2 +
  (((52 + (-64) * Real.sqrt 2) / 147 : ℝ) : ℂ))))

theorem checkX29_1 : Cert29 rowX29_1 (7255/1000) (3479/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |((-74 + (76) * Real.sqrt 2) / 49 : ℝ)| ≤ 68329/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.const (show |((41 + (236) * Real.sqrt 2) / 294 : ℝ)| ≤ 127469/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx))
      (Cert29.add (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 7 : ℝ)| ≤ 77347/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.const (show |((409 + (-134) * Real.sqrt 2) / 294 : ℝ)| ≤ 74660/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((52 + (-64) * Real.sqrt 2) / 147 : ℝ)| ≤ 26199/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])))))
    (by norm_num) (by norm_num)

def rowX29_2 (w : C4) : ℂ :=
  ((((((4 + (1) * Real.sqrt 2) / 8 : ℝ) : ℂ) * w.1 * w.1 +
  ((((-16 + (-11) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.1 +
  (((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.1)) +
  ((((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  ((((344 + (-250) * Real.sqrt 2) / 147 : ℝ) : ℂ) * w.1 +
  (((-108 + (-41) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.1 * w.2.1))) +
  (((((-577 + (92) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.1 +
  ((((12 + (-11) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1 +
  (((39 + (-48) * Real.sqrt 2) / 49 : ℝ) : ℂ) * w.2.2.1)) +
  ((((12 + (-11) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  ((((-535 + (-20) * Real.sqrt 2) / 294 : ℝ) : ℂ) * w.2.2.2 +
  (((17412 + (-11747) * Real.sqrt 2) / 4116 : ℝ) : ℂ)))))

theorem checkX29_2 : Cert29 rowX29_2 (18962/1000) (13222/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 8 : ℝ)| ≤ 67679/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-16 + (-11) * Real.sqrt 2) / 28 : ℝ)| ≤ 112703/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vx)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((344 + (-250) * Real.sqrt 2) / 147 : ℝ)| ≤ 6500/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-108 + (-41) * Real.sqrt 2) / 168 : ℝ)| ≤ 98801/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.const (show |((-577 + (92) * Real.sqrt 2) / 294 : ℝ)| ≤ 152006/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (-11) * Real.sqrt 2) / 168 : ℝ)| ≤ 2118/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)
      (Cert29.mul (Cert29.const (show |((39 + (-48) * Real.sqrt 2) / 49 : ℝ)| ≤ 58945/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (-11) * Real.sqrt 2) / 168 : ℝ)| ≤ 2118/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-535 + (-20) * Real.sqrt 2) / 294 : ℝ)| ≤ 191595/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)
      (Cert29.const (show |((17412 + (-11747) * Real.sqrt 2) / 4116 : ℝ)| ≤ 19419/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]))))))
    (by norm_num) (by norm_num)

def rowX29_3 (w : C4) : ℂ :=
  ((((((-4 + (-1) * Real.sqrt 2) / 56 : ℝ) : ℂ) * w.1 * w.1 +
  (((-8 + (5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.1) +
  ((((-8 + (5) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.1 * w.2.2.2 +
  ((((-103 + (74) * Real.sqrt 2) / 98 : ℝ) : ℂ) * w.1 +
  (((3 + (2) * Real.sqrt 2) / 3 : ℝ) : ℂ) * w.2.1 * w.2.1))) +
  (((((12 + (3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.1 * w.2.2.1 +
  ((((12 + (3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.1 * w.2.2.2 +
  (((173 + (-81) * Real.sqrt 2) / 147 : ℝ) : ℂ) * w.2.1)) +
  ((((-12 + (-1) * Real.sqrt 2) / 24 : ℝ) : ℂ) * w.2.2.1 * w.2.2.1 +
  ((((-1 + (-2) * Real.sqrt 2) / 7 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2 +
  (((-53 + (118) * Real.sqrt 2) / 98 : ℝ) : ℂ) * w.2.2.2))))

theorem checkX29_3 : Cert29 rowX29_3 (34539/1000) (25875/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-4 + (-1) * Real.sqrt 2) / 56 : ℝ)| ≤ 9670/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((-8 + (5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vy))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-8 + (5) * Real.sqrt 2) / 14 : ℝ)| ≤ 6637/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz)
      (Cert29.add (Cert29.mul (Cert29.const (show |((-103 + (74) * Real.sqrt 2) / 98 : ℝ)| ≤ 1687/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((3 + (2) * Real.sqrt 2) / 3 : ℝ)| ≤ 194282/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx))))
      (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((12 + (3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((173 + (-81) * Real.sqrt 2) / 147 : ℝ)| ≤ 39763/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx)))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-12 + (-1) * Real.sqrt 2) / 24 : ℝ)| ≤ 55894/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vy) Cert29.vy)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-1 + (-2) * Real.sqrt 2) / 7 : ℝ)| ≤ 54693/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz)
      (Cert29.mul (Cert29.const (show |((-53 + (118) * Real.sqrt 2) / 98 : ℝ)| ≤ 116203/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz)))))
    (by norm_num) (by norm_num)

def rowX29_4 (w : C4) : ℂ :=
  (((((4 + (1) * Real.sqrt 2) / 168 : ℝ) : ℂ) * w.1 * w.1 +
  (((8 + (-5) * Real.sqrt 2) / 28 : ℝ) : ℂ) * w.1 * w.2.2.2) +
  ((((-3 + (-2) * Real.sqrt 2) / 6 : ℝ) : ℂ) * w.2.1 * w.2.1 +
  ((((-12 + (-3) * Real.sqrt 2) / 14 : ℝ) : ℂ) * w.2.1 * w.2.2.2 +
  (((16 + (11) * Real.sqrt 2) / 56 : ℝ) : ℂ) * w.2.2.2 * w.2.2.2)))

theorem checkX29_4 : Cert29 rowX29_4 (22349/1000) (15586/1000) := by
  exact Cert29.weaken
    (Cert29.add (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((4 + (1) * Real.sqrt 2) / 168 : ℝ)| ≤ 3224/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.va)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((8 + (-5) * Real.sqrt 2) / 28 : ℝ)| ≤ 3319/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.va) Cert29.vz))
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-3 + (-2) * Real.sqrt 2) / 6 : ℝ)| ≤ 97142/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vx)
      (Cert29.add (Cert29.mul (Cert29.mul (Cert29.const (show |((-12 + (-3) * Real.sqrt 2) / 14 : ℝ)| ≤ 116020/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vx) Cert29.vz)
      (Cert29.mul (Cert29.mul (Cert29.const (show |((16 + (11) * Real.sqrt 2) / 56 : ℝ)| ≤ 56352/100000 by rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2])) Cert29.vz) Cert29.vz))))
    (by norm_num) (by norm_num)

def tailX29 (p : ℂ) (w : C4) :=
  rowX29_1 w + p * (rowX29_2 w + p * (rowX29_3 w + p * rowX29_4 w))

theorem tail_boundX29 : Layer29 tailX29 (41/4) (31/4) := by
  exact Layer29.weaken (Layer29.step checkX29_1 (Layer29.step checkX29_2
    (Layer29.step checkX29_3 (Layer29.start checkX29_4)))) (by norm_num) (by norm_num)

def rowX29 (p : ℂ) (w : C4) := (cx : ℂ) + p * tailX29 p w

theorem boundX29 : Layer29 rowX29 2 (7781/8000) := by
  have h : |cx| ≤ 247/1000 := by
    unfold cx; rw [abs_le]; constructor <;> linarith only [sqrt29.1,sqrt29.2]
  exact Layer29.weaken (Layer29.step (Cert29.const h) tail_boundX29)
    (by norm_num) (by norm_num)

#print axioms boundX29
end
end LimitPath
