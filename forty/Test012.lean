import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_17_27 : part 3 17 27 10 = true := by decide +kernel
theorem p3_18_0 : part 3 18 0 12 = true := by decide +kernel
theorem p3_18_12 : part 3 18 12 7 = true := by decide +kernel
theorem p3_18_19 : part 3 18 19 7 = true := by decide +kernel
theorem p3_18_26 : part 3 18 26 8 = true := by decide +kernel
theorem p3_19_0 : part 3 19 0 14 = true := by decide +kernel
theorem p3_19_14 : part 3 19 14 17 = true := by decide +kernel
theorem b3_16 : band 3 16 2 = true := by decide +kernel
theorem b3_18 : band 3 18 1 = true := by decide +kernel
end Packed.Fast
