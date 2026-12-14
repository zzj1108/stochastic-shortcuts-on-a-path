import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b4_8 : sample L26 4 8 2 = true := by decide +kernel
theorem b4_10 : sample L26 4 10 2 = true := by decide +kernel
theorem b4_12 : sample L26 4 12 2 = true := by decide +kernel
theorem b4_14 : sample L26 4 14 2 = true := by decide +kernel
theorem b4_16 : sample L26 4 16 2 = true := by decide +kernel
theorem b4_18 : sample L26 4 18 2 = true := by decide +kernel
theorem b4_20 : sample L26 4 20 2 = true := by decide +kernel
theorem b4_22 : sample L26 4 22 2 = true := by decide +kernel
theorem b4_24 : sample L26 4 24 2 = true := by decide +kernel
theorem b4_26 : sample L26 4 26 2 = true := by decide +kernel
theorem b4_28 : sample L26 4 28 2 = true := by decide +kernel
theorem b4_30 : sample L26 4 30 2 = true := by decide +kernel
end Packed.Fast
