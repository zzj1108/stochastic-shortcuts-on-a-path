import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p5_19_8 : part 5 19 8 7 = true := by decide +kernel
theorem p5_19_15 : part 5 19 15 8 = true := by decide +kernel
theorem p5_19_23 : part 5 19 23 2 = true := by decide +kernel
theorem b5_14 : band 5 14 2 = true := by decide +kernel
theorem p5_24_0 : part 5 24 0 21 = true := by decide +kernel
theorem p5_24_21 : part 5 24 21 11 = true := by decide +kernel
theorem p5_25_0 : part 5 25 0 9 = true := by decide +kernel
theorem p5_25_9 : part 5 25 9 12 = true := by decide +kernel
theorem p5_25_21 : part 5 25 21 5 = true := by decide +kernel
theorem p5_25_26 : part 5 25 26 3 = true := by decide +kernel
end Packed.Fast
