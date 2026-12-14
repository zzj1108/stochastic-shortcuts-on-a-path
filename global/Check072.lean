import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b32_12 : sample L26 32 12 2 = true := by decide +kernel
theorem b32_14 : sample L26 32 14 2 = true := by decide +kernel
theorem b32_16 : sample L26 32 16 2 = true := by decide +kernel
theorem b32_18 : sample L26 32 18 2 = true := by decide +kernel
theorem b32_20 : sample L26 32 20 2 = true := by decide +kernel
theorem b32_22 : sample L26 32 22 2 = true := by decide +kernel
theorem b32_24 : sample L26 32 24 2 = true := by decide +kernel
theorem b32_26 : sample L26 32 26 2 = true := by decide +kernel
theorem b32_28 : sample L26 32 28 2 = true := by decide +kernel
theorem b32_30 : sample L26 32 30 2 = true := by decide +kernel
theorem b32_32 : sample L26 32 32 2 = true := by decide +kernel
theorem b32_34 : sample L26 32 34 2 = true := by decide +kernel
end Packed.Fast
