import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b10_2 : sample L26 10 2 2 = true := by decide +kernel
theorem b10_4 : sample L26 10 4 2 = true := by decide +kernel
theorem b10_6 : sample L26 10 6 2 = true := by decide +kernel
theorem b10_8 : sample L26 10 8 2 = true := by decide +kernel
theorem b10_10 : sample L26 10 10 2 = true := by decide +kernel
theorem b10_12 : sample L26 10 12 2 = true := by decide +kernel
theorem b10_14 : sample L26 10 14 2 = true := by decide +kernel
theorem b10_16 : sample L26 10 16 2 = true := by decide +kernel
theorem b10_18 : sample L26 10 18 2 = true := by decide +kernel
theorem b10_20 : sample L26 10 20 2 = true := by decide +kernel
theorem b10_22 : sample L26 10 22 2 = true := by decide +kernel
theorem b10_24 : sample L26 10 24 2 = true := by decide +kernel
end Packed.Fast
