import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p2_7_19 : part 2 7 19 13 = true := by decide +kernel
theorem p2_7_32 : part 2 7 32 16 = true := by decide +kernel
theorem p2_8_0 : part 2 8 0 16 = true := by decide +kernel
theorem p2_8_16 : part 2 8 16 14 = true := by decide +kernel
theorem p2_8_30 : part 2 8 30 16 = true := by decide +kernel
theorem p2_9_0 : part 2 9 0 22 = true := by decide +kernel
theorem p2_9_22 : part 2 9 22 22 = true := by decide +kernel
theorem b2_8 : band 2 8 3 = true := by decide +kernel
theorem b2_11 : band 2 11 1 = true := by decide +kernel
end Packed.Fast
