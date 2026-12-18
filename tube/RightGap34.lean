import Track34
import Range19
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 8192
namespace LimitPath
noncomputable section
namespace Tube34
open Spread32 Split33


private theorem rad {a b x y : ℝ} (h : |a|≤x) (k : |b|≤y) : |a*b|≤x*y :=
  abs_le.mpr (mulRad19 h k)

theorem right_gap {X : Site} {r p : ℝ} (h : prob16 r) (k : |p-r|≤radius)
    (t : Track X r (25/10^6)) :
    3/1000 ≤ Split33.right (data (wire X)) p := by
  have w:=(track_inner h t).core
  unfold wire
  rw [w_formula (order19 w)]
  unfold radius at k
  simp only [Track,abs_le] at t
  rw [abs_le] at k
  have b0 : |X 0-174771/10^6|≤2030/10^6 := by rw [abs_le];constructor <;> linarith only [h.1,h.2,k,t]
  have b1 : |X 1-281289/10^6|≤4730/10^6 := by rw [abs_le];constructor <;> linarith only [h.1,h.2,k,t]
  have b2 : |X 2-681191/10^6|≤4930/10^6 := by rw [abs_le];constructor <;> linarith only [h.1,h.2,k,t]
  have b3 : |X 3-832689/10^6|≤1680/10^6 := by rw [abs_le];constructor <;> linarith only [h.1,h.2,k,t]
  have b4 : |p-1/4|≤10001/10^6 := by rw [abs_le];constructor <;> linarith only [h.1,h.2,k,t]
  simp only [Split33.right,part,gain,tollIn]
  linarith only [h.1,h.2,k,t,
    (abs_le.mp (rad (rad (rad b0 b0) b0) b4)).2,
    (abs_le.mp (rad (rad b0 b0) b0)).1,
    (abs_le.mp (rad (rad (rad b0 b0) b1) b4)).1,
    (abs_le.mp (rad (rad b0 b0) b1)).1,
    (abs_le.mp (rad (rad (rad b0 b0) b2) b4)).1,
    (abs_le.mp (rad (rad b0 b0) b2)).1,
    (abs_le.mp (rad (rad (rad b0 b0) b3) b4)).1,
    (abs_le.mp (rad (rad b0 b0) b3)).1,
    (abs_le.mp (rad (rad b0 b0) b4)).2,
    (abs_le.mp (rad b0 b0)).2,
    (abs_le.mp (rad (rad (rad b0 b1) b1) b4)).2,
    (abs_le.mp (rad (rad b0 b1) b1)).2,
    (abs_le.mp (rad (rad (rad b0 b1) b2) b4)).2,
    (abs_le.mp (rad (rad b0 b1) b2)).2,
    (abs_le.mp (rad (rad (rad b0 b1) b3) b4)).2,
    (abs_le.mp (rad (rad b0 b1) b3)).2,
    (abs_le.mp (rad (rad b0 b1) b4)).1,
    (abs_le.mp (rad b0 b1)).1,
    (abs_le.mp (rad (rad (rad b0 b2) b2) b4)).2,
    (abs_le.mp (rad (rad b0 b2) b2)).2,
    (abs_le.mp (rad (rad (rad b0 b2) b3) b4)).2,
    (abs_le.mp (rad (rad b0 b2) b3)).2,
    (abs_le.mp (rad (rad b0 b2) b4)).1,
    (abs_le.mp (rad b0 b2)).1,
    (abs_le.mp (rad (rad (rad b0 b3) b3) b4)).1,
    (abs_le.mp (rad (rad b0 b3) b3)).2,
    (abs_le.mp (rad (rad b0 b3) b4)).2,
    (abs_le.mp (rad b0 b3)).2,
    (abs_le.mp (rad b0 b4)).2,
    (abs_le.mp (rad (rad (rad b1 b1) b1) b4)).1,
    (abs_le.mp (rad (rad b1 b1) b1)).2,
    (abs_le.mp (rad (rad (rad b1 b1) b2) b4)).2,
    (abs_le.mp (rad (rad b1 b1) b2)).2,
    (abs_le.mp (rad (rad (rad b1 b1) b3) b4)).1,
    (abs_le.mp (rad (rad b1 b1) b3)).2,
    (abs_le.mp (rad (rad b1 b1) b4)).2,
    (abs_le.mp (rad b1 b1)).1,
    (abs_le.mp (rad (rad (rad b1 b2) b2) b4)).1,
    (abs_le.mp (rad (rad b1 b2) b2)).1,
    (abs_le.mp (rad (rad (rad b1 b2) b3) b4)).1,
    (abs_le.mp (rad (rad b1 b2) b3)).1,
    (abs_le.mp (rad (rad b1 b2) b4)).2,
    (abs_le.mp (rad b1 b2)).2,
    (abs_le.mp (rad (rad (rad b1 b3) b3) b4)).2,
    (abs_le.mp (rad (rad b1 b3) b3)).1,
    (abs_le.mp (rad (rad b1 b3) b4)).1,
    (abs_le.mp (rad b1 b3)).2,
    (abs_le.mp (rad b1 b4)).2,
    (abs_le.mp (rad (rad b2 b2) b4)).1,
    (abs_le.mp (rad b2 b2)).1,
    (abs_le.mp (rad (rad b2 b3) b4)).1,
    (abs_le.mp (rad b2 b3)).1,
    (abs_le.mp (rad b2 b4)).2,
    (abs_le.mp (rad (rad b3 b3) b4)).2,
    (abs_le.mp (rad b3 b3)).1,
    (abs_le.mp (rad b3 b4)).1]
#print axioms right_gap

end Tube34
end
end LimitPath
