import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p13_15_25 : part 13 15 25 15 = true := by decide +kernel
theorem p13_16_0 : part 13 16 0 2 = true := by decide +kernel
theorem p13_16_2 : part 13 16 2 1 = true := by decide +kernel
theorem p13_16_3 : part 13 16 3 7 = true := by decide +kernel
theorem p13_16_10 : part 13 16 10 7 = true := by decide +kernel
theorem p13_16_17 : part 13 16 17 1 = true := by decide +kernel
theorem p13_16_18 : part 13 16 18 5 = true := by decide +kernel
theorem p13_16_23 : part 13 16 23 6 = true := by decide +kernel
theorem p13_16_29 : part 13 16 29 9 = true := by decide +kernel
end Packed.Fast
