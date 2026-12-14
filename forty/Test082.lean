import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p16_24_0 : part 16 24 0 12 = true := by decide +kernel
theorem p16_24_12 : part 16 24 12 11 = true := by decide +kernel
theorem p16_24_23 : part 16 24 23 5 = true := by decide +kernel
theorem p16_25_0 : part 16 25 0 10 = true := by decide +kernel
theorem p16_25_10 : part 16 25 10 11 = true := by decide +kernel
theorem p16_25_21 : part 16 25 21 3 = true := by decide +kernel
theorem p16_26_0 : part 16 26 0 7 = true := by decide +kernel
theorem p16_26_7 : part 16 26 7 13 = true := by decide +kernel
theorem p16_27_0 : part 16 27 0 6 = true := by decide +kernel
end Packed.Fast
