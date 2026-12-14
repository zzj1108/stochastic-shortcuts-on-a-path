import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b31_42 : sample L26 31 42 2 = true := by decide +kernel
theorem b31_44 : sample L26 31 44 2 = true := by decide +kernel
theorem b31_46 : sample L26 31 46 2 = true := by decide +kernel
theorem b31_48 : sample L26 31 48 2 = true := by decide +kernel
theorem b31_50 : sample L26 31 50 2 = true := by decide +kernel
theorem b31_52 : sample L26 31 52 2 = true := by decide +kernel
theorem b32_0 : sample L26 32 0 2 = true := by decide +kernel
theorem b32_2 : sample L26 32 2 2 = true := by decide +kernel
theorem b32_4 : sample L26 32 4 2 = true := by decide +kernel
theorem b32_6 : sample L26 32 6 2 = true := by decide +kernel
theorem b32_8 : sample L26 32 8 2 = true := by decide +kernel
theorem b32_10 : sample L26 32 10 2 = true := by decide +kernel
end Packed.Fast
