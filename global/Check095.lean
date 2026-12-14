import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b50_0 : sample L26 50 0 6 = true := by decide +kernel
theorem b50_6 : sample L26 50 6 6 = true := by decide +kernel
theorem b50_12 : sample L26 50 12 6 = true := by decide +kernel
theorem b50_18 : sample L26 50 18 6 = true := by decide +kernel
theorem b50_24 : sample L26 50 24 6 = true := by decide +kernel
theorem b50_30 : sample L26 50 30 6 = true := by decide +kernel
theorem b50_36 : sample L26 50 36 6 = true := by decide +kernel
theorem b51_0 : sample L26 51 0 6 = true := by decide +kernel
theorem b51_6 : sample L26 51 6 6 = true := by decide +kernel
theorem b51_12 : sample L26 51 12 6 = true := by decide +kernel
theorem b51_18 : sample L26 51 18 6 = true := by decide +kernel
theorem b51_24 : sample L26 51 24 6 = true := by decide +kernel
end Packed.Fast
