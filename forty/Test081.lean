import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p16_18_19 : part 16 18 19 2 = true := by decide +kernel
theorem p16_18_21 : part 16 18 21 1 = true := by decide +kernel
theorem p16_19_0 : part 16 19 0 5 = true := by decide +kernel
theorem p16_19_5 : part 16 19 5 2 = true := by decide +kernel
theorem p16_19_7 : part 16 19 7 4 = true := by decide +kernel
theorem p16_19_11 : part 16 19 11 1 = true := by decide +kernel
theorem p16_19_12 : part 16 19 12 3 = true := by decide +kernel
theorem p16_19_15 : part 16 19 15 2 = true := by decide +kernel
theorem b16_4 : band 16 4 1 = true := by decide +kernel
theorem p16_23_0 : part 16 23 0 22 = true := by decide +kernel
theorem p16_23_22 : part 16 23 22 9 = true := by decide +kernel
end Packed.Fast
