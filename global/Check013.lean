import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b5_4 : sample L26 5 4 2 = true := by decide +kernel
theorem b5_6 : sample L26 5 6 2 = true := by decide +kernel
theorem b5_8 : sample L26 5 8 2 = true := by decide +kernel
theorem b5_10 : sample L26 5 10 2 = true := by decide +kernel
theorem b5_12 : sample L26 5 12 2 = true := by decide +kernel
theorem b5_14 : sample L26 5 14 2 = true := by decide +kernel
theorem b5_16 : sample L26 5 16 2 = true := by decide +kernel
theorem b5_18 : sample L26 5 18 2 = true := by decide +kernel
theorem b5_20 : sample L26 5 20 2 = true := by decide +kernel
theorem b5_22 : sample L26 5 22 2 = true := by decide +kernel
theorem b5_24 : sample L26 5 24 2 = true := by decide +kernel
theorem b5_26 : sample L26 5 26 2 = true := by decide +kernel
end Packed.Fast
