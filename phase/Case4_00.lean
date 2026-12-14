import Set4
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed
theorem bound4_0_0 : part 4 L4 0 0 = true := by decide +kernel
end Packed
