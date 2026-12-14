import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p14_19_19 : part 14 19 19 1 = true := by decide +kernel
theorem p14_19_20 : part 14 19 20 5 = true := by decide +kernel
theorem b14_6 : band 14 6 2 = true := by decide +kernel
theorem b14_8 : band 14 8 1 = true := by decide +kernel
theorem p14_25_0 : part 14 25 0 16 = true := by decide +kernel
theorem p14_25_16 : part 14 25 16 13 = true := by decide +kernel
theorem p14_26_0 : part 14 26 0 9 = true := by decide +kernel
theorem p14_26_9 : part 14 26 9 7 = true := by decide +kernel
end Packed.Fast
