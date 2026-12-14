import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p7_14_0 : part 7 14 0 9 = true := by decide +kernel
theorem p7_14_9 : part 7 14 9 9 = true := by decide +kernel
theorem p7_14_18 : part 7 14 18 6 = true := by decide +kernel
theorem p7_14_24 : part 7 14 24 3 = true := by decide +kernel
theorem p7_14_27 : part 7 14 27 11 = true := by decide +kernel
theorem p7_15_0 : part 7 15 0 10 = true := by decide +kernel
theorem p7_15_10 : part 7 15 10 7 = true := by decide +kernel
theorem p7_15_17 : part 7 15 17 6 = true := by decide +kernel
end Packed.Fast
