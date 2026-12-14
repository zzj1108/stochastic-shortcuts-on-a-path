import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b2_19 : band 2 19 1 = true := by decide +kernel
theorem p2_25_0 : part 2 25 0 11 = true := by decide +kernel
theorem p2_25_11 : part 2 25 11 22 = true := by decide +kernel
theorem p2_26_0 : part 2 26 0 10 = true := by decide +kernel
theorem p2_26_10 : part 2 26 10 17 = true := by decide +kernel
theorem p2_26_27 : part 2 26 27 4 = true := by decide +kernel
theorem p2_27_0 : part 2 27 0 13 = true := by decide +kernel
theorem p2_27_13 : part 2 27 13 16 = true := by decide +kernel
theorem p2_28_0 : part 2 28 0 14 = true := by decide +kernel
end Packed.Fast
