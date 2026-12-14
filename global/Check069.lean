import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b30_48 : sample L26 30 48 2 = true := by decide +kernel
theorem b30_50 : sample L26 30 50 2 = true := by decide +kernel
theorem b30_52 : sample L26 30 52 2 = true := by decide +kernel
theorem b31_0 : sample L26 31 0 2 = true := by decide +kernel
theorem b31_2 : sample L26 31 2 2 = true := by decide +kernel
theorem b31_4 : sample L26 31 4 2 = true := by decide +kernel
theorem b31_6 : sample L26 31 6 2 = true := by decide +kernel
theorem b31_8 : sample L26 31 8 2 = true := by decide +kernel
theorem b31_10 : sample L26 31 10 2 = true := by decide +kernel
theorem b31_12 : sample L26 31 12 2 = true := by decide +kernel
theorem b31_14 : sample L26 31 14 2 = true := by decide +kernel
theorem b31_16 : sample L26 31 16 2 = true := by decide +kernel
end Packed.Fast
