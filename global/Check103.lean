import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b100_0 : sample L26 100 0 12 = true := by decide +kernel
theorem b100_12 : sample L26 100 12 12 = true := by decide +kernel
theorem b101_0 : sample L26 101 0 12 = true := by decide +kernel
theorem b101_12 : sample L26 101 12 12 = true := by decide +kernel
theorem b102_0 : sample L26 102 0 12 = true := by decide +kernel
theorem b103_0 : sample L26 103 0 12 = true := by decide +kernel
theorem b113_0 : sample L26 113 0 12 = true := by decide +kernel
theorem b114_0 : sample L26 114 0 12 = true := by decide +kernel
theorem b115_0 : sample L26 115 0 12 = true := by decide +kernel
theorem b116_0 : sample L26 116 0 12 = true := by decide +kernel
theorem b127_0 : sample L26 127 0 12 = true := by decide +kernel
theorem b128_0 : sample L26 128 0 12 = true := by decide +kernel
end Packed.Fast
