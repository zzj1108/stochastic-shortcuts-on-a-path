import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p7_8_22 : part 7 8 22 7 = true := by decide +kernel
theorem p7_8_29 : part 7 8 29 6 = true := by decide +kernel
theorem p7_9_0 : part 7 9 0 17 = true := by decide +kernel
theorem p7_9_17 : part 7 9 17 12 = true := by decide +kernel
theorem p7_9_29 : part 7 9 29 1 = true := by decide +kernel
theorem b7_3 : band 7 3 1 = true := by decide +kernel
theorem p7_12_0 : part 7 12 0 31 = true := by decide +kernel
theorem p7_12_31 : part 7 12 31 12 = true := by decide +kernel
theorem p7_13_0 : part 7 13 0 14 = true := by decide +kernel
theorem p7_13_14 : part 7 13 14 12 = true := by decide +kernel
theorem p7_13_26 : part 7 13 26 15 = true := by decide +kernel
end Packed.Fast
