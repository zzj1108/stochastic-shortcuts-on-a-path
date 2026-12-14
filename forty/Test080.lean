import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p16_18_7 : part 16 18 7 1 = true := by decide +kernel
theorem p16_18_8 : part 16 18 8 1 = true := by decide +kernel
theorem p16_18_9 : part 16 18 9 4 = true := by decide +kernel
theorem p16_18_13 : part 16 18 13 1 = true := by decide +kernel
theorem p16_18_14 : part 16 18 14 1 = true := by decide +kernel
theorem p16_18_15 : part 16 18 15 1 = true := by decide +kernel
theorem p16_18_16 : part 16 18 16 3 = true := by decide +kernel
end Packed.Fast
