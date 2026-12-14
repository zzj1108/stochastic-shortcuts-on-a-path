import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p15_19_11 : part 15 19 11 3 = true := by decide +kernel
theorem p15_19_14 : part 15 19 14 3 = true := by decide +kernel
theorem p15_19_17 : part 15 19 17 4 = true := by decide +kernel
theorem b15_5 : band 15 5 1 = true := by decide +kernel
theorem b15_6 : band 15 6 1 = true := by decide +kernel
theorem p15_24_0 : part 15 24 0 21 = true := by decide +kernel
theorem p15_24_21 : part 15 24 21 9 = true := by decide +kernel
theorem p15_25_0 : part 15 25 0 15 = true := by decide +kernel
theorem p15_25_15 : part 15 25 15 7 = true := by decide +kernel
theorem p15_25_22 : part 15 25 22 5 = true := by decide +kernel
end Packed.Fast
