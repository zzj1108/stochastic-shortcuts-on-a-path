import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p3_37_7 : part 3 37 7 11 = true := by decide +kernel
theorem p3_38_0 : part 3 38 0 11 = true := by decide +kernel
theorem p3_38_11 : part 3 38 11 3 = true := by decide +kernel
theorem b3_30 : band 3 30 4 = true := by decide +kernel
theorem b3_34 : band 3 34 18 = true := by decide +kernel
theorem b4_0 : band 4 0 1 = true := by decide +kernel
theorem p4_5_0 : part 4 5 0 27 = true := by decide +kernel
theorem p4_5_27 : part 4 5 27 23 = true := by decide +kernel
theorem p4_6_0 : part 4 6 0 11 = true := by decide +kernel
theorem p4_6_11 : part 4 6 11 14 = true := by decide +kernel
end Packed.Fast
