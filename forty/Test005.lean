import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p2_15_0 : part 2 15 0 20 = true := by decide +kernel
theorem p2_15_20 : part 2 15 20 21 = true := by decide +kernel
theorem p2_16_0 : part 2 16 0 18 = true := by decide +kernel
theorem p2_16_18 : part 2 16 18 22 = true := by decide +kernel
theorem p2_17_0 : part 2 17 0 21 = true := by decide +kernel
theorem p2_17_21 : part 2 17 21 17 = true := by decide +kernel
theorem p2_18_0 : part 2 18 0 20 = true := by decide +kernel
theorem p2_18_20 : part 2 18 20 16 = true := by decide +kernel
theorem b2_16 : band 2 16 2 = true := by decide +kernel
theorem b2_18 : band 2 18 1 = true := by decide +kernel
end Packed.Fast
