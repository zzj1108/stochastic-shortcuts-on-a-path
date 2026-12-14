import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p5_8_24 : part 5 8 24 1 = true := by decide +kernel
theorem p5_8_25 : part 5 8 25 5 = true := by decide +kernel
theorem p5_8_30 : part 5 8 30 5 = true := by decide +kernel
theorem p5_8_35 : part 5 8 35 6 = true := by decide +kernel
theorem p5_9_0 : part 5 9 0 13 = true := by decide +kernel
theorem p5_9_13 : part 5 9 13 6 = true := by decide +kernel
theorem p5_9_19 : part 5 9 19 5 = true := by decide +kernel
theorem p5_9_24 : part 5 9 24 8 = true := by decide +kernel
theorem p5_9_32 : part 5 9 32 5 = true := by decide +kernel
end Packed.Fast
