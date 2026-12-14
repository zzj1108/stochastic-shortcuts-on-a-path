import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b23_7 : band 23 7 4 = true := by decide +kernel
theorem b23_11 : band 23 11 24 = true := by decide +kernel
theorem b24_0 : band 24 0 1 = true := by decide +kernel
theorem b24_1 : band 24 1 1 = true := by decide +kernel
theorem p24_26_0 : part 24 26 0 9 = true := by decide +kernel
theorem p24_26_9 : part 24 26 9 14 = true := by decide +kernel
theorem p24_27_0 : part 24 27 0 8 = true := by decide +kernel
theorem p24_27_8 : part 24 27 8 11 = true := by decide +kernel
theorem p24_28_0 : part 24 28 0 10 = true := by decide +kernel
end Packed.Fast
