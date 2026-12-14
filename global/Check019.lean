import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b7_0 : sample L26 7 0 2 = true := by decide +kernel
theorem b7_2 : sample L26 7 2 2 = true := by decide +kernel
theorem b7_4 : sample L26 7 4 2 = true := by decide +kernel
theorem b7_6 : sample L26 7 6 2 = true := by decide +kernel
theorem b7_8 : sample L26 7 8 2 = true := by decide +kernel
theorem b7_10 : sample L26 7 10 2 = true := by decide +kernel
theorem b7_12 : sample L26 7 12 2 = true := by decide +kernel
theorem b7_14 : sample L26 7 14 2 = true := by decide +kernel
theorem b7_16 : sample L26 7 16 2 = true := by decide +kernel
theorem b7_18 : sample L26 7 18 2 = true := by decide +kernel
theorem b7_20 : sample L26 7 20 2 = true := by decide +kernel
theorem b7_22 : sample L26 7 22 2 = true := by decide +kernel
end Packed.Fast
