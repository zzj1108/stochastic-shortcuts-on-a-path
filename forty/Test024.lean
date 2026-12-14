import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p4_38_0 : part 4 38 0 8 = true := by decide +kernel
theorem p4_38_8 : part 4 38 8 3 = true := by decide +kernel
theorem b4_29 : band 4 29 3 = true := by decide +kernel
theorem b4_32 : band 4 32 1 = true := by decide +kernel
theorem b4_33 : band 4 33 18 = true := by decide +kernel
theorem b5_0 : band 5 0 1 = true := by decide +kernel
theorem p5_6_0 : part 5 6 0 26 = true := by decide +kernel
theorem p5_6_26 : part 5 6 26 21 = true := by decide +kernel
theorem p5_7_0 : part 5 7 0 11 = true := by decide +kernel
theorem p5_7_11 : part 5 7 11 8 = true := by decide +kernel
end Packed.Fast
