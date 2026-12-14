import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p7_18_14 : part 7 18 14 5 = true := by decide +kernel
theorem p7_18_19 : part 7 18 19 3 = true := by decide +kernel
theorem p7_19_0 : part 7 19 0 15 = true := by decide +kernel
theorem p7_19_15 : part 7 19 15 2 = true := by decide +kernel
theorem b7_12 : band 7 12 1 = true := by decide +kernel
theorem b7_13 : band 7 13 1 = true := by decide +kernel
theorem p7_24_0 : part 7 24 0 16 = true := by decide +kernel
theorem p7_24_16 : part 7 24 16 12 = true := by decide +kernel
theorem p7_25_0 : part 7 25 0 10 = true := by decide +kernel
theorem p7_25_10 : part 7 25 10 10 = true := by decide +kernel
theorem p7_25_20 : part 7 25 20 4 = true := by decide +kernel
end Packed.Fast
