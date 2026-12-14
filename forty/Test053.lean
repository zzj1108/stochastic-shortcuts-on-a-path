import Tree
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b11_0 : band 11 0 4 = true := by decide +kernel
theorem b11_4 : band 11 4 2 = true := by decide +kernel
theorem b11_6 : band 11 6 3 = true := by decide +kernel
theorem b11_9 : band 11 9 4 = true := by decide +kernel
theorem b11_13 : band 11 13 3 = true := by decide +kernel
theorem b11_16 : band 11 16 10 = true := by decide +kernel
theorem b11_26 : band 11 26 19 = true := by decide +kernel
theorem b12_0 : band 12 0 2 = true := by decide +kernel
theorem b12_2 : band 12 2 1 = true := by decide +kernel
end Packed.Fast
