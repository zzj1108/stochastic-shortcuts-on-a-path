import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b15_60 : sample L26 15 60 2 = true := by decide +kernel
theorem b15_62 : sample L26 15 62 2 = true := by decide +kernel
theorem b15_64 : sample L26 15 64 2 = true := by decide +kernel
theorem b16_0 : sample L26 16 0 2 = true := by decide +kernel
theorem b16_2 : sample L26 16 2 2 = true := by decide +kernel
theorem b16_4 : sample L26 16 4 2 = true := by decide +kernel
theorem b16_6 : sample L26 16 6 2 = true := by decide +kernel
theorem b16_8 : sample L26 16 8 2 = true := by decide +kernel
theorem b16_10 : sample L26 16 10 2 = true := by decide +kernel
theorem b16_12 : sample L26 16 12 2 = true := by decide +kernel
theorem b16_14 : sample L26 16 14 2 = true := by decide +kernel
theorem b16_16 : sample L26 16 16 2 = true := by decide +kernel
end Packed.Fast
