import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_7_10 : part 3 7 10 9 = true := by decide +kernel
theorem p3_7_19 : part 3 7 19 7 = true := by decide +kernel
theorem p3_7_26 : part 3 7 26 9 = true := by decide +kernel
theorem p3_7_35 : part 3 7 35 12 = true := by decide +kernel
theorem p3_8_0 : part 3 8 0 9 = true := by decide +kernel
theorem p3_8_9 : part 3 8 9 11 = true := by decide +kernel
theorem p3_8_20 : part 3 8 20 5 = true := by decide +kernel
theorem p3_8_25 : part 3 8 25 9 = true := by decide +kernel
end Packed.Fast
