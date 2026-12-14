import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p24_28_10 : part 24 28 10 4 = true := by decide +kernel
theorem b24_5 : band 24 5 3 = true := by decide +kernel
theorem b24_8 : band 24 8 3 = true := by decide +kernel
theorem b24_11 : band 24 11 23 = true := by decide +kernel
theorem b25_0 : band 25 0 1 = true := by decide +kernel
theorem p25_26_0 : part 25 26 0 13 = true := by decide +kernel
theorem p25_26_13 : part 25 26 13 7 = true := by decide +kernel
theorem p25_27_0 : part 25 27 0 2 = true := by decide +kernel
theorem p25_27_2 : part 25 27 2 6 = true := by decide +kernel
theorem p25_27_8 : part 25 27 8 7 = true := by decide +kernel
theorem p25_28_0 : part 25 28 0 6 = true := by decide +kernel
end Packed.Fast
