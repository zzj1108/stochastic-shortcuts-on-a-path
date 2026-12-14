import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p8_24_0 : part 8 24 0 11 = true := by decide +kernel
theorem p8_24_11 : part 8 24 11 7 = true := by decide +kernel
theorem p8_24_18 : part 8 24 18 7 = true := by decide +kernel
theorem p8_25_0 : part 8 25 0 3 = true := by decide +kernel
theorem p8_25_3 : part 8 25 3 1 = true := by decide +kernel
theorem p8_25_4 : part 8 25 4 6 = true := by decide +kernel
theorem p8_25_10 : part 8 25 10 6 = true := by decide +kernel
theorem p8_25_16 : part 8 25 16 5 = true := by decide +kernel
theorem p8_26_0 : part 8 26 0 6 = true := by decide +kernel
theorem p8_26_6 : part 8 26 6 7 = true := by decide +kernel
theorem p8_26_13 : part 8 26 13 3 = true := by decide +kernel
end Packed.Fast
