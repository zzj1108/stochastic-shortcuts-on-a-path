import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b6_2 : sample L26 6 2 2 = true := by decide +kernel
theorem b6_4 : sample L26 6 4 2 = true := by decide +kernel
theorem b6_6 : sample L26 6 6 2 = true := by decide +kernel
theorem b6_8 : sample L26 6 8 2 = true := by decide +kernel
theorem b6_10 : sample L26 6 10 2 = true := by decide +kernel
theorem b6_12 : sample L26 6 12 2 = true := by decide +kernel
theorem b6_14 : sample L26 6 14 2 = true := by decide +kernel
theorem b6_16 : sample L26 6 16 2 = true := by decide +kernel
theorem b6_18 : sample L26 6 18 2 = true := by decide +kernel
theorem b6_20 : sample L26 6 20 2 = true := by decide +kernel
theorem b6_22 : sample L26 6 22 2 = true := by decide +kernel
theorem b6_24 : sample L26 6 24 2 = true := by decide +kernel
end Packed.Fast
