import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p17_17_16 : part 17 17 16 7 = true := by decide +kernel
theorem p17_18_0 : part 17 18 0 7 = true := by decide +kernel
theorem p17_18_7 : part 17 18 7 6 = true := by decide +kernel
theorem p17_18_13 : part 17 18 13 5 = true := by decide +kernel
theorem p17_19_0 : part 17 19 0 5 = true := by decide +kernel
theorem p17_19_5 : part 17 19 5 7 = true := by decide +kernel
theorem b17_3 : band 17 3 1 = true := by decide +kernel
theorem p17_23_0 : part 17 23 0 18 = true := by decide +kernel
theorem p17_23_18 : part 17 23 18 11 = true := by decide +kernel
theorem p17_24_0 : part 17 24 0 8 = true := by decide +kernel
end Packed.Fast
