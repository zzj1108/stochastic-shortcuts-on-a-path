import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b20_2 : sample L26 20 2 2 = true := by decide +kernel
theorem b20_4 : sample L26 20 4 2 = true := by decide +kernel
theorem b20_6 : sample L26 20 6 2 = true := by decide +kernel
theorem b20_8 : sample L26 20 8 2 = true := by decide +kernel
theorem b20_10 : sample L26 20 10 2 = true := by decide +kernel
theorem b20_12 : sample L26 20 12 2 = true := by decide +kernel
theorem b20_14 : sample L26 20 14 2 = true := by decide +kernel
theorem b20_16 : sample L26 20 16 2 = true := by decide +kernel
theorem b20_18 : sample L26 20 18 2 = true := by decide +kernel
theorem b20_20 : sample L26 20 20 2 = true := by decide +kernel
theorem b20_22 : sample L26 20 22 2 = true := by decide +kernel
theorem b20_24 : sample L26 20 24 2 = true := by decide +kernel
end Packed.Fast
