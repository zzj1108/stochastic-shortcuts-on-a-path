import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p15_28_7 : part 15 28 7 4 = true := by decide +kernel
theorem p15_28_11 : part 15 28 11 3 = true := by decide +kernel
theorem b15_12 : band 15 12 1 = true := by decide +kernel
theorem b15_13 : band 15 13 2 = true := by decide +kernel
theorem p15_35_0 : part 15 35 0 13 = true := by decide +kernel
theorem p15_35_13 : part 15 35 13 4 = true := by decide +kernel
theorem b15_16 : band 15 16 1 = true := by decide +kernel
theorem b15_17 : band 15 17 4 = true := by decide +kernel
theorem b15_21 : band 15 21 20 = true := by decide +kernel
end Packed.Fast
