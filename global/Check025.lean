import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b9_0 : sample L26 9 0 2 = true := by decide +kernel
theorem b9_2 : sample L26 9 2 2 = true := by decide +kernel
theorem b9_4 : sample L26 9 4 2 = true := by decide +kernel
theorem b9_6 : sample L26 9 6 2 = true := by decide +kernel
theorem b9_8 : sample L26 9 8 2 = true := by decide +kernel
theorem b9_10 : sample L26 9 10 2 = true := by decide +kernel
theorem b9_12 : sample L26 9 12 2 = true := by decide +kernel
theorem b9_14 : sample L26 9 14 2 = true := by decide +kernel
theorem b9_16 : sample L26 9 16 2 = true := by decide +kernel
theorem b9_18 : sample L26 9 18 2 = true := by decide +kernel
theorem b9_20 : sample L26 9 20 2 = true := by decide +kernel
theorem b9_22 : sample L26 9 22 2 = true := by decide +kernel
end Packed.Fast
