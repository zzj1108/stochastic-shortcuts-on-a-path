import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b8_16 : band 8 16 1 = true := by decide +kernel
theorem b8_17 : band 8 17 3 = true := by decide +kernel
theorem b8_20 : band 8 20 1 = true := by decide +kernel
theorem b8_21 : band 8 21 2 = true := by decide +kernel
theorem b8_23 : band 8 23 24 = true := by decide +kernel
theorem b9_0 : band 9 0 2 = true := by decide +kernel
theorem b9_2 : band 9 2 1 = true := by decide +kernel
theorem p9_13_0 : part 9 13 0 15 = true := by decide +kernel
theorem p9_13_15 : part 9 13 15 17 = true := by decide +kernel
theorem p9_13_32 : part 9 13 32 5 = true := by decide +kernel
theorem p9_14_0 : part 9 14 0 9 = true := by decide +kernel
end Packed.Fast
