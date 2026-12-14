import Numerics
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 10000
namespace EndPell
open Pell

/-- V = 8(H+h). The positive root in n²/(H+h) is 28 + 20√2. -/
def test (n V : Int) := 4*(n*n*n*n)-28*(n*n*V)-V*V

-- First sort factors with numerals to the right, then expose all
-- numerical multipliers to the linear arithmetic solver.
macro "collectTerms" : tactic => `(tactic|(
  simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.neg_mul,Int.mul_neg,
    Int.mul_one,Int.one_mul,Int.mul_zero,Int.zero_mul]
  simp only [Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  simp only [← Int.mul_assoc]
  omega))

macro "positiveSum" : tactic => `(tactic|(
  apply Int.add_pos_of_nonneg_of_pos
  · repeat' first | assumption | apply Int.add_nonneg | apply Int.mul_nonneg | decide
  · decide))

private theorem posA (a b c : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 < 1280*a*a*a + 1280*a*a*b + 1840*a*a*c + 11391*a*a + 400*a*b*b + 940*a*b*c + 6328*a*b + 3812*a*c + 20826*a + 40*b*b*b + 120*b*b*c + 872*b*b + 996*b*c + 5536*b + 2084*c + 10927 := by
  positiveSum

private theorem expandA (a w z : Int) :
    test (z+w+2) (2*(w+1)*(z-w)+(a-1)) =
    (31*a*a - 60*a*w*w + 84*a*w - 6*a - 80*w*w*w + 356*w*w + 460*w + z*(-20*a*w - 92*a + 120*w*w + 36*w + 20) + 175) + (norm z w + a)*(-32*a - 28*w*w - 192*w + 4*z*z + z*(-40*w - 24) - 104) := by
  unfold test norm
  collectTerms

private theorem certA (a b c : Int) :
    (let w := 4*a+b+4
     let z := w+c
     31*a*a - 60*a*w*w + 84*a*w - 6*a - 80*w*w*w + 356*w*w + 460*w + z*(-20*a*w - 92*a + 120*w*w + 36*w + 20) + 175) =
    1280*a*a*a + 1280*a*a*b + 1840*a*a*c + 11391*a*a + 400*a*b*b + 940*a*b*c + 6328*a*b + 3812*a*c + 20826*a + 40*b*b*b + 120*b*b*c + 872*b*b + 996*b*c + 5536*b + 2084*c + 10927 := by
  dsimp only
  collectTerms

theorem sideA (a w z : Int) (ha : 0≤a) (hw : 4*a+4≤w)
    (hz : w≤z) (h : norm z w = -a) :
    0 < test (z+w+2) (2*(w+1)*(z-w)+(a-1)) := by
  rw [expandA,show norm z w + a = 0 by omega,Int.zero_mul,Int.add_zero]
  have h0 := posA a (w-4*a-4) (z-w) ha (by omega) (by omega)
  rw [← certA] at h0
  dsimp only at h0
  rw [show 4*a+(w-4*a-4)+4=w by omega,show w+(z-w)=z by omega] at h0
  exact h0

#print axioms sideA

private theorem posB (a b c : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 < 6720*a*a*a + 5280*a*a*b + 480*a*a*c + 21540*a*a + 1380*a*b*b + 280*a*b*c + 11128*a*b + 1208*a*c + 22428*a + 120*b*b*b + 40*b*b*c + 1436*b*b + 328*b*c + 5728*b + 672*c + 7616 := by
  positiveSum

private theorem expandB (a w z : Int) :
    test (z+w) ((z+1)*(2*w-z-1)+(a+1)) =
    (4*a*a - 20*a*w*w + 64*a*w - 4*a + 80*w*w*w - 12*w*w + z*(-40*a*w + 56*a + 40*w*w + 8*w)) + (norm z w - a)*(5*a - 2*w*w + 68*w + 31*z*z + z*(20*w + 52) - 4) := by
  unfold test norm
  collectTerms

private theorem certB (a b c : Int) :
    (let w := 4*a+b+4
     let z := w+c
     4*a*a - 20*a*w*w + 64*a*w - 4*a + 80*w*w*w - 12*w*w + z*(-40*a*w + 56*a + 40*w*w + 8*w)) =
    6720*a*a*a + 5280*a*a*b + 480*a*a*c + 21540*a*a + 1380*a*b*b + 280*a*b*c + 11128*a*b + 1208*a*c + 22428*a + 120*b*b*b + 40*b*b*c + 1436*b*b + 328*b*c + 5728*b + 672*c + 7616 := by
  dsimp only
  collectTerms

theorem sideB (a w z : Int) (ha : 0≤a) (hw : 4*a+4≤w)
    (hz : w≤z) (h : norm z w = a) :
    0 < test (z+w) ((z+1)*(2*w-z-1)+(a+1)) := by
  rw [expandB,show norm z w - a = 0 by omega,Int.zero_mul,Int.add_zero]
  have h0 := posB a (w-4*a-4) (z-w) ha (by omega) (by omega)
  rw [← certB] at h0
  dsimp only at h0
  rw [show 4*a+(w-4*a-4)+4=w by omega,show w+(z-w)=z by omega] at h0
  exact h0

#print axioms sideB

private theorem posC (a b c : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 < 16960*a*a*a + 12960*a*a*b + 1760*a*a*c + 52004*a*a + 3300*a*b*b + 920*a*b*c + 26424*a*b + 3680*a*c + 52896*a + 280*b*b*b + 120*b*b*c + 3356*b*b + 960*b*c + 13408*b + 1920*c + 17856 := by
  positiveSum

private theorem expandC (a w z : Int) :
    test (z+w) ((z-1)*(2*w-z-1)+(a-1)) =
    (4*a*a - 20*a*w*w + 56*a*w + 160*w*w*w - 4*w*w + z*(-40*a*w + 120*w*w)) + (norm z w - a)*(5*a - 2*w*w + 20*w*z + 52*w + 31*z*z) := by
  unfold test norm
  collectTerms

private theorem certC (a b c : Int) :
    (let w := 4*a+b+4
     let z := w+c
     4*a*a - 20*a*w*w + 56*a*w + 160*w*w*w - 4*w*w + z*(-40*a*w + 120*w*w)) =
    16960*a*a*a + 12960*a*a*b + 1760*a*a*c + 52004*a*a + 3300*a*b*b + 920*a*b*c + 26424*a*b + 3680*a*c + 52896*a + 280*b*b*b + 120*b*b*c + 3356*b*b + 960*b*c + 13408*b + 1920*c + 17856 := by
  dsimp only
  collectTerms

theorem sideC (a w z : Int) (ha : 0≤a) (hw : 4*a+4≤w)
    (hz : w≤z) (h : norm z w = a) :
    0 < test (z+w) ((z-1)*(2*w-z-1)+(a-1)) := by
  rw [expandC,show norm z w - a = 0 by omega,Int.zero_mul,Int.add_zero]
  have h0 := posC a (w-4*a-4) (z-w) ha (by omega) (by omega)
  rw [← certC] at h0
  dsimp only at h0
  rw [show 4*a+(w-4*a-4)+4=w by omega,show w+(z-w)=z by omega] at h0
  exact h0

#print axioms sideC

private theorem posD (a b c : Int) (ha : 0≤a) (hb : 0≤b) (hc : 0≤c) :
    0 < 6080*a*a*a + 4320*a*a*b + 80*a*a*c + 13713*a*a + 1020*a*b*b + 20*a*b*c + 6460*a*b + 1488*a*c + 10422*a + 80*b*b*b + 756*b*b + 316*b*c + 2388*b + 1264*c + 2625 := by
  positiveSum

private theorem expandD (a w z : Int) :
    -test (z+w+2) (2*w*(z+1-w)+(a+1)) =
    (-31*a*a + 60*a*w*w + 20*a*w*z - 68*a*w + 144*a*z + 182*a + 80*w*w*w - 204*w*w + 316*w*z + 180*w + 49) + (40*w*w+16)*(2*w-z) + (norm z w + a)*(32*a + 28*w*w + 184*w - 4*z*z + z*(40*w - 32) - 68) := by
  unfold test norm
  collectTerms

private theorem certD (a b c : Int) :
    (let w := 4*a+b+4
     let z := c;
     -31*a*a + 60*a*w*w + 20*a*w*z - 68*a*w + 144*a*z + 182*a + 80*w*w*w - 204*w*w + 316*w*z + 180*w + 49) =
    6080*a*a*a + 4320*a*a*b + 80*a*a*c + 13713*a*a + 1020*a*b*b + 20*a*b*c + 6460*a*b + 1488*a*c + 10422*a + 80*b*b*b + 756*b*b + 316*b*c + 2388*b + 1264*c + 2625 := by
  dsimp only
  collectTerms

theorem sideD (a w z : Int) (ha : 0≤a) (hw : 4*a+4≤w)
    (hz : 0≤z ∧ z≤2*w) (h : norm z w = -a) :
    0 < -test (z+w+2) (2*w*(z+1-w)+(a+1)) := by
  rw [expandD,show norm z w + a = 0 by omega,Int.zero_mul,Int.add_zero]
  refine Int.add_pos_of_pos_of_nonneg ?_ ?_
  · have h0 := posD a (w-4*a-4) z ha (by omega) hz.1
    rw [← certD] at h0
    dsimp only at h0
    rw [show 4*a+(w-4*a-4)+4=w by omega] at h0
    exact h0
  · have hw0 : 0≤w := by omega
    exact Int.mul_nonneg (Int.add_nonneg (Int.mul_nonneg (Int.mul_nonneg (by decide) hw0) hw0) (by decide)) (by omega)

#print axioms sideD

end EndPell
