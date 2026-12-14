import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b30_0 : sample L26 30 0 2 = true := by decide +kernel
theorem b30_2 : sample L26 30 2 2 = true := by decide +kernel
theorem b30_4 : sample L26 30 4 2 = true := by decide +kernel
theorem b30_6 : sample L26 30 6 2 = true := by decide +kernel
theorem b30_8 : sample L26 30 8 2 = true := by decide +kernel
theorem b30_10 : sample L26 30 10 2 = true := by decide +kernel
theorem b30_12 : sample L26 30 12 2 = true := by decide +kernel
theorem b30_14 : sample L26 30 14 2 = true := by decide +kernel
theorem b30_16 : sample L26 30 16 2 = true := by decide +kernel
theorem b30_18 : sample L26 30 18 2 = true := by decide +kernel
theorem b30_20 : sample L26 30 20 2 = true := by decide +kernel
theorem b30_22 : sample L26 30 22 2 = true := by decide +kernel
end Packed.Fast
