import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b48_12 : sample L26 48 12 6 = true := by decide +kernel
theorem b48_18 : sample L26 48 18 6 = true := by decide +kernel
theorem b48_24 : sample L26 48 24 6 = true := by decide +kernel
theorem b48_30 : sample L26 48 30 6 = true := by decide +kernel
theorem b48_36 : sample L26 48 36 6 = true := by decide +kernel
theorem b49_0 : sample L26 49 0 6 = true := by decide +kernel
theorem b49_6 : sample L26 49 6 6 = true := by decide +kernel
theorem b49_12 : sample L26 49 12 6 = true := by decide +kernel
theorem b49_18 : sample L26 49 18 6 = true := by decide +kernel
theorem b49_24 : sample L26 49 24 6 = true := by decide +kernel
theorem b49_30 : sample L26 49 30 6 = true := by decide +kernel
theorem b49_36 : sample L26 49 36 6 = true := by decide +kernel
end Packed.Fast
