import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b60_24 : sample L26 60 24 6 = true := by decide +kernel
theorem b60_30 : sample L26 60 30 6 = true := by decide +kernel
theorem b61_0 : sample L26 61 0 6 = true := by decide +kernel
theorem b61_6 : sample L26 61 6 6 = true := by decide +kernel
theorem b61_12 : sample L26 61 12 6 = true := by decide +kernel
theorem b61_18 : sample L26 61 18 6 = true := by decide +kernel
theorem b61_24 : sample L26 61 24 6 = true := by decide +kernel
theorem b61_30 : sample L26 61 30 6 = true := by decide +kernel
theorem b62_0 : sample L26 62 0 6 = true := by decide +kernel
theorem b62_6 : sample L26 62 6 6 = true := by decide +kernel
theorem b62_12 : sample L26 62 12 6 = true := by decide +kernel
theorem b62_18 : sample L26 62 18 6 = true := by decide +kernel
end Packed.Fast
