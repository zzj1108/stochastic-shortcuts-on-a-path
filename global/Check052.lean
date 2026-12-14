import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b20_50 : sample L26 20 50 2 = true := by decide +kernel
theorem b20_52 : sample L26 20 52 2 = true := by decide +kernel
theorem b20_54 : sample L26 20 54 2 = true := by decide +kernel
theorem b20_56 : sample L26 20 56 2 = true := by decide +kernel
theorem b20_58 : sample L26 20 58 2 = true := by decide +kernel
theorem b20_60 : sample L26 20 60 2 = true := by decide +kernel
theorem b21_0 : sample L26 21 0 2 = true := by decide +kernel
theorem b21_2 : sample L26 21 2 2 = true := by decide +kernel
theorem b21_4 : sample L26 21 4 2 = true := by decide +kernel
theorem b21_6 : sample L26 21 6 2 = true := by decide +kernel
theorem b21_8 : sample L26 21 8 2 = true := by decide +kernel
theorem b21_10 : sample L26 21 10 2 = true := by decide +kernel
end Packed.Fast
