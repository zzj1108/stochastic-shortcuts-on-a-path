import Set5
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed
theorem bound5_0_0 : part 5 L5 0 0 = true := by decide +kernel
theorem bound5_1_0 : part 5 L5 1 0 = true := by decide +kernel
theorem bound5_2_0 : part 5 L5 2 0 = true := by decide +kernel
theorem bound5_3_0 : part 5 L5 3 0 = true := by decide +kernel
end Packed
