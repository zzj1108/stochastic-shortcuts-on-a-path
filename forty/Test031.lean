import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p5_26_0 : part 5 26 0 10 = true := by decide +kernel
theorem p5_26_10 : part 5 26 10 10 = true := by decide +kernel
theorem p5_26_20 : part 5 26 20 6 = true := by decide +kernel
theorem p5_27_0 : part 5 27 0 9 = true := by decide +kernel
theorem p5_27_9 : part 5 27 9 9 = true := by decide +kernel
theorem p5_27_18 : part 5 27 18 4 = true := by decide +kernel
theorem p5_28_0 : part 5 28 0 7 = true := by decide +kernel
theorem p5_28_7 : part 5 28 7 6 = true := by decide +kernel
end Packed.Fast
