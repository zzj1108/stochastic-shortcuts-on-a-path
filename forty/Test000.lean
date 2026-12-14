import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b0_0 : band 0 0 4 = true := by decide +kernel
theorem b0_4 : band 0 4 4 = true := by decide +kernel
theorem b0_8 : band 0 8 4 = true := by decide +kernel
theorem b0_12 : band 0 12 3 = true := by decide +kernel
theorem b0_15 : band 0 15 2 = true := by decide +kernel
theorem b0_17 : band 0 17 4 = true := by decide +kernel
theorem b0_21 : band 0 21 5 = true := by decide +kernel
theorem b0_26 : band 0 26 9 = true := by decide +kernel
theorem b0_35 : band 0 35 20 = true := by decide +kernel
end Packed.Fast
