import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p8_16_17 : part 8 16 17 1 = true := by decide +kernel
theorem p8_16_18 : part 8 16 18 5 = true := by decide +kernel
theorem p8_16_23 : part 8 16 23 5 = true := by decide +kernel
theorem p8_17_0 : part 8 17 0 15 = true := by decide +kernel
theorem p8_17_15 : part 8 17 15 5 = true := by decide +kernel
theorem p8_17_20 : part 8 17 20 3 = true := by decide +kernel
theorem b8_9 : band 8 9 1 = true := by decide +kernel
theorem b8_10 : band 8 10 2 = true := by decide +kernel
theorem b8_12 : band 8 12 1 = true := by decide +kernel
end Packed.Fast
