import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b1_0 : sample L26 1 0 2 = true := by decide +kernel
theorem b1_2 : sample L26 1 2 2 = true := by decide +kernel
theorem b1_4 : sample L26 1 4 2 = true := by decide +kernel
theorem b1_6 : sample L26 1 6 2 = true := by decide +kernel
theorem b1_8 : sample L26 1 8 2 = true := by decide +kernel
theorem b1_10 : sample L26 1 10 2 = true := by decide +kernel
theorem b1_12 : sample L26 1 12 2 = true := by decide +kernel
theorem b1_14 : sample L26 1 14 2 = true := by decide +kernel
theorem b1_16 : sample L26 1 16 2 = true := by decide +kernel
theorem b1_18 : sample L26 1 18 2 = true := by decide +kernel
theorem b1_20 : sample L26 1 20 2 = true := by decide +kernel
theorem b1_22 : sample L26 1 22 2 = true := by decide +kernel
end Packed.Fast
