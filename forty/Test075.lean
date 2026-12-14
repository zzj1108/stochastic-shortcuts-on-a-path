import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p15_18_20 : part 15 18 20 1 = true := by decide +kernel
theorem p15_18_21 : part 15 18 21 1 = true := by decide +kernel
theorem p15_18_22 : part 15 18 22 3 = true := by decide +kernel
theorem p15_18_25 : part 15 18 25 1 = true := by decide +kernel
theorem p15_19_0 : part 15 19 0 6 = true := by decide +kernel
theorem p15_19_6 : part 15 19 6 1 = true := by decide +kernel
theorem p15_19_7 : part 15 19 7 4 = true := by decide +kernel
end Packed.Fast
