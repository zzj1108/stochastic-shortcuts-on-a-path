import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p7_26_0 : part 7 26 0 8 = true := by decide +kernel
theorem p7_26_8 : part 7 26 8 7 = true := by decide +kernel
theorem p7_26_15 : part 7 26 15 5 = true := by decide +kernel
theorem p7_27_0 : part 7 27 0 7 = true := by decide +kernel
theorem p7_27_7 : part 7 27 7 5 = true := by decide +kernel
theorem p7_27_12 : part 7 27 12 3 = true := by decide +kernel
theorem b7_18 : band 7 18 1 = true := by decide +kernel
theorem b7_19 : band 7 19 2 = true := by decide +kernel
theorem b7_21 : band 7 21 1 = true := by decide +kernel
theorem b7_22 : band 7 22 1 = true := by decide +kernel
end Packed.Fast
