import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b6_0 : band 6 0 1 = true := by decide +kernel
theorem p6_7_0 : part 6 7 0 23 = true := by decide +kernel
theorem p6_7_23 : part 6 7 23 9 = true := by decide +kernel
theorem p6_7_32 : part 6 7 32 10 = true := by decide +kernel
theorem p6_8_0 : part 6 8 0 10 = true := by decide +kernel
theorem p6_8_10 : part 6 8 10 7 = true := by decide +kernel
theorem p6_8_17 : part 6 8 17 5 = true := by decide +kernel
theorem p6_8_22 : part 6 8 22 2 = true := by decide +kernel
theorem p6_8_24 : part 6 8 24 1 = true := by decide +kernel
theorem p6_8_25 : part 6 8 25 5 = true := by decide +kernel
end Packed.Fast
