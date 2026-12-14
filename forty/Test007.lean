import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p2_28_14 : part 2 28 14 12 = true := by decide +kernel
theorem b2_24 : band 2 24 2 = true := by decide +kernel
theorem b2_26 : band 2 26 2 = true := by decide +kernel
theorem b2_28 : band 2 28 1 = true := by decide +kernel
theorem b2_29 : band 2 29 1 = true := by decide +kernel
theorem b2_30 : band 2 30 6 = true := by decide +kernel
theorem b2_36 : band 2 36 17 = true := by decide +kernel
theorem b3_0 : band 3 0 1 = true := by decide +kernel
theorem p3_4_0 : part 3 4 0 35 = true := by decide +kernel
theorem p3_4_35 : part 3 4 35 16 = true := by decide +kernel
theorem p3_5_0 : part 3 5 0 13 = true := by decide +kernel
end Packed.Fast
