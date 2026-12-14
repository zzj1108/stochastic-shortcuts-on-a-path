import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b12_7 : band 12 7 1 = true := by decide +kernel
theorem b12_8 : band 12 8 3 = true := by decide +kernel
theorem p12_25_0 : part 12 25 0 22 = true := by decide +kernel
theorem p12_25_22 : part 12 25 22 10 = true := by decide +kernel
theorem p12_26_0 : part 12 26 0 20 = true := by decide +kernel
theorem p12_26_20 : part 12 26 20 10 = true := by decide +kernel
theorem p12_27_0 : part 12 27 0 19 = true := by decide +kernel
theorem p12_27_19 : part 12 27 19 8 = true := by decide +kernel
theorem p12_28_0 : part 12 28 0 19 = true := by decide +kernel
theorem p12_28_19 : part 12 28 19 5 = true := by decide +kernel
theorem b12_15 : band 12 15 3 = true := by decide +kernel
end Packed.Fast
