import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b7_23 : band 7 23 1 = true := by decide +kernel
theorem b7_24 : band 7 24 24 = true := by decide +kernel
theorem b8_0 : band 8 0 1 = true := by decide +kernel
theorem b8_1 : band 8 1 2 = true := by decide +kernel
theorem p8_12_0 : part 8 12 0 28 = true := by decide +kernel
theorem p8_12_28 : part 8 12 28 14 = true := by decide +kernel
theorem p8_13_0 : part 8 13 0 11 = true := by decide +kernel
theorem p8_13_11 : part 8 13 11 9 = true := by decide +kernel
theorem p8_13_20 : part 8 13 20 11 = true := by decide +kernel
theorem p8_13_31 : part 8 13 31 8 = true := by decide +kernel
end Packed.Fast
