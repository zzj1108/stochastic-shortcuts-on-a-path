import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p13_25_0 : part 13 25 0 16 = true := by decide +kernel
theorem p13_25_16 : part 13 25 16 15 = true := by decide +kernel
theorem p13_26_0 : part 13 26 0 9 = true := by decide +kernel
theorem p13_26_9 : part 13 26 9 9 = true := by decide +kernel
theorem p13_26_18 : part 13 26 18 10 = true := by decide +kernel
theorem p13_27_0 : part 13 27 0 9 = true := by decide +kernel
theorem p13_27_9 : part 13 27 9 11 = true := by decide +kernel
theorem p13_27_20 : part 13 27 20 5 = true := by decide +kernel
theorem p13_28_0 : part 13 28 0 11 = true := by decide +kernel
end Packed.Fast
