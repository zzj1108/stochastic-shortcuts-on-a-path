import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_8_34 : part 3 8 34 7 = true := by decide +kernel
theorem p3_8_41 : part 3 8 41 4 = true := by decide +kernel
theorem p3_9_0 : part 3 9 0 15 = true := by decide +kernel
theorem p3_9_15 : part 3 9 15 11 = true := by decide +kernel
theorem p3_9_26 : part 3 9 26 16 = true := by decide +kernel
theorem b3_7 : band 3 7 3 = true := by decide +kernel
theorem p3_14_0 : part 3 14 0 30 = true := by decide +kernel
theorem p3_14_30 : part 3 14 30 12 = true := by decide +kernel
theorem p3_15_0 : part 3 15 0 17 = true := by decide +kernel
end Packed.Fast
