import Set26
import Boxes
set_option Elab.async false
set_option maxHeartbeats 0
set_option maxRecDepth 100000
namespace Packed.Fast
theorem b45_32 : sample L26 45 32 2 = true := by decide +kernel
theorem b45_34 : sample L26 45 34 2 = true := by decide +kernel
theorem b45_36 : sample L26 45 36 2 = true := by decide +kernel
theorem b45_38 : sample L26 45 38 2 = true := by decide +kernel
theorem b45_40 : sample L26 45 40 2 = true := by decide +kernel
theorem b45_42 : sample L26 45 42 2 = true := by decide +kernel
theorem b46_0 : sample L26 46 0 2 = true := by decide +kernel
theorem b46_2 : sample L26 46 2 2 = true := by decide +kernel
theorem b46_4 : sample L26 46 4 2 = true := by decide +kernel
theorem b46_6 : sample L26 46 6 2 = true := by decide +kernel
theorem b46_8 : sample L26 46 8 2 = true := by decide +kernel
theorem b46_10 : sample L26 46 10 2 = true := by decide +kernel
end Packed.Fast
