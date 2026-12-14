import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p6_8_30 : part 6 8 30 5 = true := by decide +kernel
theorem p6_8_35 : part 6 8 35 3 = true := by decide +kernel
theorem p6_9_0 : part 6 9 0 14 = true := by decide +kernel
theorem p6_9_14 : part 6 9 14 7 = true := by decide +kernel
theorem p6_9_21 : part 6 9 21 3 = true := by decide +kernel
theorem p6_9_24 : part 6 9 24 5 = true := by decide +kernel
theorem p6_9_29 : part 6 9 29 5 = true := by decide +kernel
theorem b6_4 : band 6 4 1 = true := by decide +kernel
theorem p6_12_0 : part 6 12 0 37 = true := by decide +kernel
theorem p6_12_37 : part 6 12 37 7 = true := by decide +kernel
theorem p6_13_0 : part 6 13 0 14 = true := by decide +kernel
end Packed.Fast
