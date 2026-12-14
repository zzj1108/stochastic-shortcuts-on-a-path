import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem p18_26_0 : part 18 26 0 5 = true := by decide +kernel
theorem p18_26_5 : part 18 26 5 7 = true := by decide +kernel
theorem b18_7 : band 18 7 4 = true := by decide +kernel
theorem b18_11 : band 18 11 27 = true := by decide +kernel
theorem b19_0 : band 19 0 2 = true := by decide +kernel
theorem b19_2 : band 19 2 1 = true := by decide +kernel
theorem p19_24_0 : part 19 24 0 11 = true := by decide +kernel
theorem p19_24_11 : part 19 24 11 7 = true := by decide +kernel
theorem p19_25_0 : part 19 25 0 8 = true := by decide +kernel
theorem p19_25_8 : part 19 25 8 5 = true := by decide +kernel
end Packed.Fast
