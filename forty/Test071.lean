import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b14_23 : band 14 23 19 = true := by decide +kernel
theorem p15_15_0 : part 15 15 0 25 = true := by decide +kernel
theorem p15_15_25 : part 15 15 25 12 = true := by decide +kernel
theorem p15_16_0 : part 15 16 0 3 = true := by decide +kernel
theorem p15_16_3 : part 15 16 3 8 = true := by decide +kernel
theorem p15_16_11 : part 15 16 11 12 = true := by decide +kernel
theorem p15_16_23 : part 15 16 23 6 = true := by decide +kernel
theorem p15_16_29 : part 15 16 29 5 = true := by decide +kernel
theorem p15_17_0 : part 15 17 0 1 = true := by decide +kernel
theorem p15_17_1 : part 15 17 1 1 = true := by decide +kernel
end Packed.Fast
