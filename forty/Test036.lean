import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p6_16_0 : part 6 16 0 17 = true := by decide +kernel
theorem p6_16_17 : part 6 16 17 17 = true := by decide +kernel
theorem p6_17_0 : part 6 17 0 14 = true := by decide +kernel
theorem p6_17_14 : part 6 17 14 7 = true := by decide +kernel
theorem p6_17_21 : part 6 17 21 9 = true := by decide +kernel
theorem p6_18_0 : part 6 18 0 8 = true := by decide +kernel
theorem p6_18_8 : part 6 18 8 6 = true := by decide +kernel
theorem p6_18_14 : part 6 18 14 1 = true := by decide +kernel
theorem p6_18_15 : part 6 18 15 1 = true := by decide +kernel
end Packed.Fast
