import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p16_27_6 : part 16 27 6 9 = true := by decide +kernel
theorem p16_28_0 : part 16 28 0 5 = true := by decide +kernel
theorem p16_28_5 : part 16 28 5 5 = true := by decide +kernel
theorem b16_11 : band 16 11 2 = true := by decide +kernel
theorem b16_13 : band 16 13 1 = true := by decide +kernel
theorem b16_14 : band 16 14 1 = true := by decide +kernel
theorem b16_15 : band 16 15 1 = true := by decide +kernel
theorem b16_16 : band 16 16 24 = true := by decide +kernel
theorem p17_17_0 : part 17 17 0 16 = true := by decide +kernel
end Packed.Fast
