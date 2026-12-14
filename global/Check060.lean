import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b24_2 : sample L26 24 2 2 = true := by decide +kernel
theorem b24_4 : sample L26 24 4 2 = true := by decide +kernel
theorem b24_6 : sample L26 24 6 2 = true := by decide +kernel
theorem b24_8 : sample L26 24 8 2 = true := by decide +kernel
theorem b24_10 : sample L26 24 10 2 = true := by decide +kernel
theorem b24_12 : sample L26 24 12 2 = true := by decide +kernel
theorem b24_14 : sample L26 24 14 2 = true := by decide +kernel
theorem b24_16 : sample L26 24 16 2 = true := by decide +kernel
theorem b24_18 : sample L26 24 18 2 = true := by decide +kernel
theorem b24_20 : sample L26 24 20 2 = true := by decide +kernel
theorem b24_22 : sample L26 24 22 2 = true := by decide +kernel
theorem b24_24 : sample L26 24 24 2 = true := by decide +kernel
end Packed.Fast
