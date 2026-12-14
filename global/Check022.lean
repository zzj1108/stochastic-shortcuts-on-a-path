import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b8_0 : sample L26 8 0 2 = true := by decide +kernel
theorem b8_2 : sample L26 8 2 2 = true := by decide +kernel
theorem b8_4 : sample L26 8 4 2 = true := by decide +kernel
theorem b8_6 : sample L26 8 6 2 = true := by decide +kernel
theorem b8_8 : sample L26 8 8 2 = true := by decide +kernel
theorem b8_10 : sample L26 8 10 2 = true := by decide +kernel
theorem b8_12 : sample L26 8 12 2 = true := by decide +kernel
theorem b8_14 : sample L26 8 14 2 = true := by decide +kernel
theorem b8_16 : sample L26 8 16 2 = true := by decide +kernel
theorem b8_18 : sample L26 8 18 2 = true := by decide +kernel
theorem b8_20 : sample L26 8 20 2 = true := by decide +kernel
theorem b8_22 : sample L26 8 22 2 = true := by decide +kernel
end Packed.Fast
