import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p4_18_26 : part 4 18 26 4 = true := by decide +kernel
theorem p4_18_30 : part 4 18 30 2 = true := by decide +kernel
theorem p4_19_0 : part 4 19 0 12 = true := by decide +kernel
theorem p4_19_12 : part 4 19 12 7 = true := by decide +kernel
theorem p4_19_19 : part 4 19 19 8 = true := by decide +kernel
theorem p4_19_27 : part 4 19 27 1 = true := by decide +kernel
theorem b4_15 : band 4 15 2 = true := by decide +kernel
theorem p4_24_0 : part 4 24 0 22 = true := by decide +kernel
theorem p4_24_22 : part 4 24 22 11 = true := by decide +kernel
theorem p4_25_0 : part 4 25 0 16 = true := by decide +kernel
theorem p4_25_16 : part 4 25 16 15 = true := by decide +kernel
end Packed.Fast
