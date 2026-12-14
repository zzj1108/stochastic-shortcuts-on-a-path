import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p8_14_0 : part 8 14 0 5 = true := by decide +kernel
theorem p8_14_5 : part 8 14 5 7 = true := by decide +kernel
theorem p8_14_12 : part 8 14 12 6 = true := by decide +kernel
theorem p8_14_18 : part 8 14 18 5 = true := by decide +kernel
theorem p8_14_23 : part 8 14 23 2 = true := by decide +kernel
theorem p8_14_25 : part 8 14 25 4 = true := by decide +kernel
theorem p8_14_29 : part 8 14 29 7 = true := by decide +kernel
theorem p8_15_0 : part 8 15 0 6 = true := by decide +kernel
theorem p8_15_6 : part 8 15 6 5 = true := by decide +kernel
end Packed.Fast
