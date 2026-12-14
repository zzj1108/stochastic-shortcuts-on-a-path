import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b17_8 : band 17 8 1 = true := by decide +kernel
theorem b17_9 : band 17 9 2 = true := by decide +kernel
theorem b17_11 : band 17 11 1 = true := by decide +kernel
theorem b17_12 : band 17 12 1 = true := by decide +kernel
theorem b17_13 : band 17 13 2 = true := by decide +kernel
theorem b17_15 : band 17 15 24 = true := by decide +kernel
theorem b18_0 : band 18 0 1 = true := by decide +kernel
theorem b18_1 : band 18 1 1 = true := by decide +kernel
theorem b18_2 : band 18 2 1 = true := by decide +kernel
theorem p18_23_0 : part 18 23 0 16 = true := by decide +kernel
theorem p18_23_16 : part 18 23 16 10 = true := by decide +kernel
end Packed.Fast
