import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p4_28_14 : part 4 28 14 7 = true := by decide +kernel
theorem p4_29_0 : part 4 29 0 14 = true := by decide +kernel
theorem p4_29_14 : part 4 29 14 3 = true := by decide +kernel
theorem b4_23 : band 4 23 2 = true := by decide +kernel
theorem p4_35_0 : part 4 35 0 21 = true := by decide +kernel
theorem p4_35_21 : part 4 35 21 1 = true := by decide +kernel
theorem p4_36_0 : part 4 36 0 9 = true := by decide +kernel
theorem p4_36_9 : part 4 36 9 10 = true := by decide +kernel
theorem p4_37_0 : part 4 37 0 8 = true := by decide +kernel
theorem p4_37_8 : part 4 37 8 7 = true := by decide +kernel
end Packed.Fast
