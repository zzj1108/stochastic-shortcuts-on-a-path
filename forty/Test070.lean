import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p14_29_0 : part 14 29 0 10 = true := by decide +kernel
theorem p14_29_10 : part 14 29 10 3 = true := by decide +kernel
theorem b14_14 : band 14 14 2 = true := by decide +kernel
theorem p14_35_0 : part 14 35 0 15 = true := by decide +kernel
theorem p14_35_15 : part 14 35 15 5 = true := by decide +kernel
theorem p14_36_0 : part 14 36 0 8 = true := by decide +kernel
theorem p14_36_8 : part 14 36 8 8 = true := by decide +kernel
theorem p14_37_0 : part 14 37 0 7 = true := by decide +kernel
theorem p14_37_7 : part 14 37 7 5 = true := by decide +kernel
theorem b14_19 : band 14 19 1 = true := by decide +kernel
theorem b14_20 : band 14 20 3 = true := by decide +kernel
end Packed.Fast
