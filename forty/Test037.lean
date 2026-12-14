import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p6_18_16 : part 6 18 16 5 = true := by decide +kernel
theorem p6_18_21 : part 6 18 21 3 = true := by decide +kernel
theorem p6_18_24 : part 6 18 24 2 = true := by decide +kernel
theorem p6_19_0 : part 6 19 0 11 = true := by decide +kernel
theorem p6_19_11 : part 6 19 11 6 = true := by decide +kernel
theorem p6_19_17 : part 6 19 17 4 = true := by decide +kernel
theorem b6_13 : band 6 13 2 = true := by decide +kernel
theorem p6_24_0 : part 6 24 0 18 = true := by decide +kernel
theorem p6_24_18 : part 6 24 18 12 = true := by decide +kernel
theorem p6_25_0 : part 6 25 0 11 = true := by decide +kernel
end Packed.Fast
