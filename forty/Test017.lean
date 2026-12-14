import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p4_8_0 : part 4 8 0 7 = true := by decide +kernel
theorem p4_8_7 : part 4 8 7 6 = true := by decide +kernel
theorem p4_8_13 : part 4 8 13 4 = true := by decide +kernel
theorem p4_8_17 : part 4 8 17 5 = true := by decide +kernel
theorem p4_8_22 : part 4 8 22 2 = true := by decide +kernel
theorem p4_8_24 : part 4 8 24 5 = true := by decide +kernel
theorem p4_8_29 : part 4 8 29 5 = true := by decide +kernel
theorem p4_8_34 : part 4 8 34 8 = true := by decide +kernel
theorem p4_8_42 : part 4 8 42 1 = true := by decide +kernel
end Packed.Fast
