import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_5_13 : part 3 5 13 15 = true := by decide +kernel
theorem p3_5_28 : part 3 5 28 17 = true := by decide +kernel
theorem p3_5_45 : part 3 5 45 5 = true := by decide +kernel
theorem p3_6_0 : part 3 6 0 10 = true := by decide +kernel
theorem p3_6_10 : part 3 6 10 10 = true := by decide +kernel
theorem p3_6_20 : part 3 6 20 7 = true := by decide +kernel
theorem p3_6_27 : part 3 6 27 10 = true := by decide +kernel
theorem p3_6_37 : part 3 6 37 12 = true := by decide +kernel
theorem p3_7_0 : part 3 7 0 10 = true := by decide +kernel
end Packed.Fast
