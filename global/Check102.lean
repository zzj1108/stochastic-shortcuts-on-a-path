import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b86_0 : sample L26 86 0 12 = true := by decide +kernel
theorem b86_12 : sample L26 86 12 12 = true := by decide +kernel
theorem b87_0 : sample L26 87 0 12 = true := by decide +kernel
theorem b87_12 : sample L26 87 12 12 = true := by decide +kernel
theorem b88_0 : sample L26 88 0 12 = true := by decide +kernel
theorem b88_12 : sample L26 88 12 12 = true := by decide +kernel
theorem b89_0 : sample L26 89 0 12 = true := by decide +kernel
theorem b89_12 : sample L26 89 12 12 = true := by decide +kernel
theorem b90_0 : sample L26 90 0 12 = true := by decide +kernel
theorem b90_12 : sample L26 90 12 12 = true := by decide +kernel
theorem b99_0 : sample L26 99 0 12 = true := by decide +kernel
theorem b99_12 : sample L26 99 12 12 = true := by decide +kernel
end Packed.Fast
