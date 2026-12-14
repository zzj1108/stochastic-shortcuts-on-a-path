import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b1_72 : sample L26 1 72 2 = true := by decide +kernel
theorem b1_74 : sample L26 1 74 2 = true := by decide +kernel
theorem b1_76 : sample L26 1 76 2 = true := by decide +kernel
theorem b2_0 : sample L26 2 0 2 = true := by decide +kernel
theorem b2_2 : sample L26 2 2 2 = true := by decide +kernel
theorem b2_4 : sample L26 2 4 2 = true := by decide +kernel
theorem b2_6 : sample L26 2 6 2 = true := by decide +kernel
theorem b2_8 : sample L26 2 8 2 = true := by decide +kernel
theorem b2_10 : sample L26 2 10 2 = true := by decide +kernel
theorem b2_12 : sample L26 2 12 2 = true := by decide +kernel
theorem b2_14 : sample L26 2 14 2 = true := by decide +kernel
theorem b2_16 : sample L26 2 16 2 = true := by decide +kernel
end Packed.Fast
