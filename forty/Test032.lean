import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p5_28_13 : part 5 28 13 5 = true := by decide +kernel
theorem b5_21 : band 5 21 2 = true := by decide +kernel
theorem b5_23 : band 5 23 1 = true := by decide +kernel
theorem p5_35_0 : part 5 35 0 13 = true := by decide +kernel
theorem p5_35_13 : part 5 35 13 7 = true := by decide +kernel
theorem p5_36_0 : part 5 36 0 13 = true := by decide +kernel
theorem p5_36_13 : part 5 36 13 3 = true := by decide +kernel
theorem b5_26 : band 5 26 1 = true := by decide +kernel
theorem b5_27 : band 5 27 3 = true := by decide +kernel
theorem b5_30 : band 5 30 20 = true := by decide +kernel
end Packed.Fast
