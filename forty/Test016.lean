import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p4_6_25 : part 4 6 25 7 = true := by decide +kernel
theorem p4_6_32 : part 4 6 32 8 = true := by decide +kernel
theorem p4_6_40 : part 4 6 40 8 = true := by decide +kernel
theorem p4_7_0 : part 4 7 0 9 = true := by decide +kernel
theorem p4_7_9 : part 4 7 9 8 = true := by decide +kernel
theorem p4_7_17 : part 4 7 17 7 = true := by decide +kernel
theorem p4_7_24 : part 4 7 24 6 = true := by decide +kernel
theorem p4_7_30 : part 4 7 30 5 = true := by decide +kernel
theorem p4_7_35 : part 4 7 35 11 = true := by decide +kernel
end Packed.Fast
