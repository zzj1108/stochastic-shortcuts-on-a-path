import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p4_9_0 : part 4 9 0 13 = true := by decide +kernel
theorem p4_9_13 : part 4 9 13 8 = true := by decide +kernel
theorem p4_9_21 : part 4 9 21 7 = true := by decide +kernel
theorem p4_9_28 : part 4 9 28 12 = true := by decide +kernel
theorem b4_6 : band 4 6 2 = true := by decide +kernel
theorem b4_8 : band 4 8 1 = true := by decide +kernel
theorem p4_14_0 : part 4 14 0 35 = true := by decide +kernel
theorem p4_14_35 : part 4 14 35 7 = true := by decide +kernel
theorem p4_15_0 : part 4 15 0 19 = true := by decide +kernel
end Packed.Fast
