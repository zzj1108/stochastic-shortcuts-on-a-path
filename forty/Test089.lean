import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b19_5 : band 19 5 32 = true := by decide +kernel
theorem b22_0 : band 22 0 4 = true := by decide +kernel
theorem b22_4 : band 22 4 6 = true := by decide +kernel
theorem b22_10 : band 22 10 26 = true := by decide +kernel
theorem b23_0 : band 23 0 2 = true := by decide +kernel
theorem b23_2 : band 23 2 1 = true := by decide +kernel
theorem p23_26_0 : part 23 26 0 24 = true := by decide +kernel
theorem p23_26_24 : part 23 26 24 2 = true := by decide +kernel
theorem b23_4 : band 23 4 1 = true := by decide +kernel
theorem b23_5 : band 23 5 2 = true := by decide +kernel
end Packed.Fast
