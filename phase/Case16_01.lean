import Set16
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed
theorem bound16_2_1 : part 16 L16 2 1 = true := by decide +kernel
theorem bound16_2_2 : part 16 L16 2 2 = true := by decide +kernel
theorem bound16_2_3 : part 16 L16 2 3 = true := by decide +kernel
theorem bound16_2_4 : part 16 L16 2 4 = true := by decide +kernel
theorem bound16_2_5 : part 16 L16 2 5 = true := by decide +kernel
theorem bound16_2_6 : part 16 L16 2 6 = true := by decide +kernel
theorem bound16_3_0 : part 16 L16 3 0 = true := by decide +kernel
theorem bound16_3_1 : part 16 L16 3 1 = true := by decide +kernel
theorem bound16_3_2 : part 16 L16 3 2 = true := by decide +kernel
theorem bound16_3_3 : part 16 L16 3 3 = true := by decide +kernel
theorem bound16_3_4 : part 16 L16 3 4 = true := by decide +kernel
theorem bound16_3_5 : part 16 L16 3 5 = true := by decide +kernel
theorem bound16_3_6 : part 16 L16 3 6 = true := by decide +kernel
theorem bound16_4_0 : part 16 L16 4 0 = true := by decide +kernel
theorem bound16_4_1 : part 16 L16 4 1 = true := by decide +kernel
theorem bound16_4_2 : part 16 L16 4 2 = true := by decide +kernel
end Packed
