import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p2_4_0 : part 2 4 0 33 = true := by decide +kernel
theorem p2_4_33 : part 2 4 33 18 = true := by decide +kernel
theorem p2_5_0 : part 2 5 0 20 = true := by decide +kernel
theorem p2_5_20 : part 2 5 20 17 = true := by decide +kernel
theorem p2_5_37 : part 2 5 37 13 = true := by decide +kernel
theorem p2_6_0 : part 2 6 0 20 = true := by decide +kernel
theorem p2_6_20 : part 2 6 20 17 = true := by decide +kernel
theorem p2_6_37 : part 2 6 37 12 = true := by decide +kernel
theorem p2_7_0 : part 2 7 0 19 = true := by decide +kernel
end Packed.Fast
