import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_15_17 : part 3 15 17 12 = true := by decide +kernel
theorem p3_15_29 : part 3 15 29 12 = true := by decide +kernel
theorem p3_16_0 : part 3 16 0 10 = true := by decide +kernel
theorem p3_16_10 : part 3 16 10 8 = true := by decide +kernel
theorem p3_16_18 : part 3 16 18 11 = true := by decide +kernel
theorem p3_16_29 : part 3 16 29 10 = true := by decide +kernel
theorem p3_17_0 : part 3 17 0 10 = true := by decide +kernel
theorem p3_17_10 : part 3 17 10 9 = true := by decide +kernel
theorem p3_17_19 : part 3 17 19 8 = true := by decide +kernel
end Packed.Fast
