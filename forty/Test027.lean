import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b5_5 : band 5 5 1 = true := by decide +kernel
theorem b5_6 : band 5 6 1 = true := by decide +kernel
theorem p5_13_0 : part 5 13 0 21 = true := by decide +kernel
theorem p5_13_21 : part 5 13 21 22 = true := by decide +kernel
theorem p5_14_0 : part 5 14 0 25 = true := by decide +kernel
theorem p5_14_25 : part 5 14 25 16 = true := by decide +kernel
theorem p5_15_0 : part 5 15 0 24 = true := by decide +kernel
theorem p5_15_24 : part 5 15 24 15 = true := by decide +kernel
theorem p5_16_0 : part 5 16 0 17 = true := by decide +kernel
end Packed.Fast
