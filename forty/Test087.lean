import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p18_24_0 : part 18 24 0 5 = true := by decide +kernel
theorem p18_24_5 : part 18 24 5 9 = true := by decide +kernel
theorem p18_24_14 : part 18 24 14 4 = true := by decide +kernel
theorem p18_24_18 : part 18 24 18 4 = true := by decide +kernel
theorem p18_25_0 : part 18 25 0 3 = true := by decide +kernel
theorem p18_25_3 : part 18 25 3 1 = true := by decide +kernel
theorem p18_25_4 : part 18 25 4 6 = true := by decide +kernel
theorem p18_25_10 : part 18 25 10 3 = true := by decide +kernel
theorem p18_25_13 : part 18 25 13 4 = true := by decide +kernel
end Packed.Fast
