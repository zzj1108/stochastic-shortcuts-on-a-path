import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p16_16_0 : part 16 16 0 18 = true := by decide +kernel
theorem p16_16_18 : part 16 16 18 13 = true := by decide +kernel
theorem p16_17_0 : part 16 17 0 7 = true := by decide +kernel
theorem p16_17_7 : part 16 17 7 7 = true := by decide +kernel
theorem p16_17_14 : part 16 17 14 2 = true := by decide +kernel
theorem p16_17_16 : part 16 17 16 5 = true := by decide +kernel
theorem p16_17_21 : part 16 17 21 4 = true := by decide +kernel
theorem p16_17_25 : part 16 17 25 2 = true := by decide +kernel
theorem p16_18_0 : part 16 18 0 4 = true := by decide +kernel
theorem p16_18_4 : part 16 18 4 3 = true := by decide +kernel
end Packed.Fast
