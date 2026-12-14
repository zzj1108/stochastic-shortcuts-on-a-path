import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p13_28_11 : part 13 28 11 10 = true := by decide +kernel
theorem b13_14 : band 13 14 1 = true := by decide +kernel
theorem b13_15 : band 13 15 2 = true := by decide +kernel
theorem p13_35_0 : part 13 35 0 10 = true := by decide +kernel
theorem p13_35_10 : part 13 35 10 12 = true := by decide +kernel
theorem p13_36_0 : part 13 36 0 3 = true := by decide +kernel
theorem p13_36_3 : part 13 36 3 10 = true := by decide +kernel
theorem p13_36_13 : part 13 36 13 6 = true := by decide +kernel
theorem p13_37_0 : part 13 37 0 6 = true := by decide +kernel
end Packed.Fast
