import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b12_18 : band 12 18 1 = true := by decide +kernel
theorem b12_19 : band 12 19 1 = true := by decide +kernel
theorem b12_20 : band 12 20 3 = true := by decide +kernel
theorem b12_23 : band 12 23 21 = true := by decide +kernel
theorem b13_0 : band 13 0 1 = true := by decide +kernel
theorem p13_14_0 : part 13 14 0 25 = true := by decide +kernel
theorem p13_14_25 : part 13 14 25 17 = true := by decide +kernel
theorem p13_15_0 : part 13 15 0 3 = true := by decide +kernel
theorem p13_15_3 : part 13 15 3 1 = true := by decide +kernel
theorem p13_15_4 : part 13 15 4 14 = true := by decide +kernel
theorem p13_15_18 : part 13 15 18 7 = true := by decide +kernel
end Packed.Fast
