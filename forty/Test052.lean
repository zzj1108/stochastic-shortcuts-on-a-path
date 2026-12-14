import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p9_16_10 : part 9 16 10 7 = true := by decide +kernel
theorem p9_16_17 : part 9 16 17 7 = true := by decide +kernel
theorem p9_17_0 : part 9 17 0 16 = true := by decide +kernel
theorem p9_17_16 : part 9 17 16 3 = true := by decide +kernel
theorem b9_8 : band 9 8 3 = true := by decide +kernel
theorem b9_11 : band 9 11 1 = true := by decide +kernel
theorem p9_24_0 : part 9 24 0 20 = true := by decide +kernel
theorem p9_24_20 : part 9 24 20 2 = true := by decide +kernel
theorem p9_25_0 : part 9 25 0 10 = true := by decide +kernel
theorem p9_25_10 : part 9 25 10 7 = true := by decide +kernel
theorem b9_14 : band 9 14 5 = true := by decide +kernel
theorem b9_19 : band 9 19 27 = true := by decide +kernel
end Packed.Fast
