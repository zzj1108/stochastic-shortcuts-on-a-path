import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b1_0 : band 1 0 3 = true := by decide +kernel
theorem b1_3 : band 1 3 1 = true := by decide +kernel
theorem b1_4 : band 1 4 1 = true := by decide +kernel
theorem b1_5 : band 1 5 1 = true := by decide +kernel
theorem b1_6 : band 1 6 1 = true := by decide +kernel
theorem b1_7 : band 1 7 1 = true := by decide +kernel
theorem b1_8 : band 1 8 3 = true := by decide +kernel
theorem b1_11 : band 1 11 2 = true := by decide +kernel
theorem b1_13 : band 1 13 1 = true := by decide +kernel
theorem b1_14 : band 1 14 1 = true := by decide +kernel
end Packed.Fast
