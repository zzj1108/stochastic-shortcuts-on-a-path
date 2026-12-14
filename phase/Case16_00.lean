import Set16
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed
theorem bound16_0_0 : part 16 L16 0 0 = true := by decide +kernel
theorem bound16_0_1 : part 16 L16 0 1 = true := by decide +kernel
theorem bound16_0_2 : part 16 L16 0 2 = true := by decide +kernel
theorem bound16_0_3 : part 16 L16 0 3 = true := by decide +kernel
theorem bound16_0_4 : part 16 L16 0 4 = true := by decide +kernel
theorem bound16_0_5 : part 16 L16 0 5 = true := by decide +kernel
theorem bound16_0_6 : part 16 L16 0 6 = true := by decide +kernel
theorem bound16_1_0 : part 16 L16 1 0 = true := by decide +kernel
theorem bound16_1_1 : part 16 L16 1 1 = true := by decide +kernel
theorem bound16_1_2 : part 16 L16 1 2 = true := by decide +kernel
theorem bound16_1_3 : part 16 L16 1 3 = true := by decide +kernel
theorem bound16_1_4 : part 16 L16 1 4 = true := by decide +kernel
theorem bound16_1_5 : part 16 L16 1 5 = true := by decide +kernel
theorem bound16_1_6 : part 16 L16 1 6 = true := by decide +kernel
theorem bound16_2_0 : part 16 L16 2 0 = true := by decide +kernel
end Packed
