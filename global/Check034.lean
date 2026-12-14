import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b12_8 : sample L26 12 8 2 = true := by decide +kernel
theorem b12_10 : sample L26 12 10 2 = true := by decide +kernel
theorem b12_12 : sample L26 12 12 2 = true := by decide +kernel
theorem b12_14 : sample L26 12 14 2 = true := by decide +kernel
theorem b12_16 : sample L26 12 16 2 = true := by decide +kernel
theorem b12_18 : sample L26 12 18 2 = true := by decide +kernel
theorem b12_20 : sample L26 12 20 2 = true := by decide +kernel
theorem b12_22 : sample L26 12 22 2 = true := by decide +kernel
theorem b12_24 : sample L26 12 24 2 = true := by decide +kernel
theorem b12_26 : sample L26 12 26 2 = true := by decide +kernel
theorem b12_28 : sample L26 12 28 2 = true := by decide +kernel
theorem b12_30 : sample L26 12 30 2 = true := by decide +kernel
end Packed.Fast
