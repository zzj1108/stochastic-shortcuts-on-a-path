import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b1_15 : band 1 15 1 = true := by decide +kernel
theorem b1_16 : band 1 16 1 = true := by decide +kernel
theorem b1_17 : band 1 17 3 = true := by decide +kernel
theorem b1_20 : band 1 20 1 = true := by decide +kernel
theorem b1_21 : band 1 21 1 = true := by decide +kernel
theorem b1_22 : band 1 22 1 = true := by decide +kernel
theorem b1_23 : band 1 23 1 = true := by decide +kernel
theorem b1_24 : band 1 24 3 = true := by decide +kernel
theorem b1_27 : band 1 27 9 = true := by decide +kernel
theorem b1_36 : band 1 36 18 = true := by decide +kernel
theorem b2_0 : band 2 0 2 = true := by decide +kernel
end Packed.Fast
