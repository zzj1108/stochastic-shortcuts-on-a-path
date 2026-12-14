import Comparison
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
namespace Reentry
open Finset

namespace Obstruction
open Path Shortcuts
def A : Profile := ⟨6592,9530,3797⟩
def B : Profile := ⟨6504,9589,3793⟩
def C : Profile := ⟨6478,9476,3802⟩
set_option maxHeartbeats 0 in
theorem realA : feasible 34 A := by
  refine ⟨(4,20),(4,29),(12,29),by unfold legal admissible;decide,?_⟩
  decide +kernel
set_option maxHeartbeats 0 in
theorem realB : feasible 34 B := by
  refine ⟨(4,20),(4,29),(13,29),by unfold legal admissible;decide,?_⟩
  decide +kernel
set_option maxHeartbeats 0 in
theorem realC : feasible 34 C := by
  refine ⟨(3,20),(3,29),(12,29),by unfold legal admissible;decide,?_⟩
  decide +kernel
theorem gapB (x : ℝ) : F A x-F B x=88-59*x+4*x^2 := by
  norm_num [F,A,B];ring
theorem gapC (x : ℝ) : F A x-F C x=114+54*x-5*x^2 := by
  norm_num [F,A,C];ring

theorem twice : Flips A B := by
  apply flips_of (x:=1) (y:=2) (z:=14) (by norm_num) (by norm_num) (by norm_num)
  all_goals rw [gapB];norm_num

theorem shield (x : ℝ) (hx : 2≤x) : ¬ Best (feasible 34) A (price x) := by
  intro a
  have hp : 0<x := by linarith
  rcases le_total x 13 with h|h
  · have u : F A x<F B x := by
      apply sub_neg.mp;rw [gapB]
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr h)]
    exact (not_le.mpr ((compare_price _ _ hp).mpr u)) (a.2 B realB)
  · have u : F A x<F C x := by
      apply sub_neg.mp;rw [gapC]
      nlinarith only [h,sq_nonneg (x-13)]
    exact (not_le.mpr ((compare_price _ _ hp).mpr u)) (a.2 C realC)

#print axioms realA
#print axioms realB
#print axioms realC
#print axioms twice
#print axioms shield
end Obstruction
end Reentry
