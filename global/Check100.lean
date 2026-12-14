import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b71_0 : sample L26 71 0 6 = true := by decide +kernel
theorem b71_6 : sample L26 71 6 6 = true := by decide +kernel
theorem b71_12 : sample L26 71 12 6 = true := by decide +kernel
theorem b71_18 : sample L26 71 18 6 = true := by decide +kernel
theorem b71_24 : sample L26 71 24 6 = true := by decide +kernel
theorem b72_0 : sample L26 72 0 6 = true := by decide +kernel
theorem b72_6 : sample L26 72 6 6 = true := by decide +kernel
theorem b72_12 : sample L26 72 12 6 = true := by decide +kernel
theorem b72_18 : sample L26 72 18 6 = true := by decide +kernel
theorem b72_24 : sample L26 72 24 6 = true := by decide +kernel
theorem b73_0 : sample L26 73 0 12 = true := by decide +kernel
theorem b73_12 : sample L26 73 12 12 = true := by decide +kernel
end Packed.Fast
