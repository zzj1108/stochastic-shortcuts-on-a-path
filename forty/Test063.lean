import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p14_16_2 : part 14 16 2 1 = true := by decide +kernel
theorem p14_16_3 : part 14 16 3 1 = true := by decide +kernel
theorem p14_16_4 : part 14 16 4 7 = true := by decide +kernel
theorem p14_16_11 : part 14 16 11 6 = true := by decide +kernel
theorem p14_16_17 : part 14 16 17 5 = true := by decide +kernel
theorem p14_16_22 : part 14 16 22 1 = true := by decide +kernel
theorem p14_16_23 : part 14 16 23 1 = true := by decide +kernel
theorem p14_16_24 : part 14 16 24 4 = true := by decide +kernel
end Packed.Fast
