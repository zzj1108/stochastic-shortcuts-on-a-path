import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_25_0 : part 3 25 0 12 = true := by decide +kernel
theorem p3_25_12 : part 3 25 12 20 = true := by decide +kernel
theorem p3_26_0 : part 3 26 0 9 = true := by decide +kernel
theorem p3_26_9 : part 3 26 9 7 = true := by decide +kernel
theorem p3_26_16 : part 3 26 16 14 = true := by decide +kernel
theorem p3_27_0 : part 3 27 0 10 = true := by decide +kernel
theorem p3_27_10 : part 3 27 10 13 = true := by decide +kernel
theorem p3_27_23 : part 3 27 23 4 = true := by decide +kernel
theorem p3_28_0 : part 3 28 0 11 = true := by decide +kernel
end Packed.Fast
