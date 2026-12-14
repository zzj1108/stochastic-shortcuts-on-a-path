import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b6_20 : band 6 20 2 = true := by decide +kernel
theorem b6_22 : band 6 22 1 = true := by decide +kernel
theorem p6_35_0 : part 6 35 0 14 = true := by decide +kernel
theorem p6_35_14 : part 6 35 14 3 = true := by decide +kernel
theorem p6_36_0 : part 6 36 0 3 = true := by decide +kernel
theorem p6_36_3 : part 6 36 3 10 = true := by decide +kernel
theorem b6_25 : band 6 25 4 = true := by decide +kernel
theorem b6_29 : band 6 29 20 = true := by decide +kernel
theorem b7_0 : band 7 0 1 = true := by decide +kernel
theorem p7_8_0 : part 7 8 0 22 = true := by decide +kernel
end Packed.Fast
