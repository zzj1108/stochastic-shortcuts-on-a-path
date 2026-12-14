import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b62_24 : sample L26 62 24 6 = true := by decide +kernel
theorem b62_30 : sample L26 62 30 6 = true := by decide +kernel
theorem b63_0 : sample L26 63 0 6 = true := by decide +kernel
theorem b63_6 : sample L26 63 6 6 = true := by decide +kernel
theorem b63_12 : sample L26 63 12 6 = true := by decide +kernel
theorem b63_18 : sample L26 63 18 6 = true := by decide +kernel
theorem b63_24 : sample L26 63 24 6 = true := by decide +kernel
theorem b64_0 : sample L26 64 0 6 = true := by decide +kernel
theorem b64_6 : sample L26 64 6 6 = true := by decide +kernel
theorem b64_12 : sample L26 64 12 6 = true := by decide +kernel
theorem b64_18 : sample L26 64 18 6 = true := by decide +kernel
theorem b64_24 : sample L26 64 24 6 = true := by decide +kernel
end Packed.Fast
