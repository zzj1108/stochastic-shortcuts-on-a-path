import Appendix.RC41Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N41
open Cert
private theorem check18_0 : sample.check ((15,30),3668) entries=true := by decide +kernel
private theorem check18_1 : sample.check ((15,31),3765) entries=true := by decide +kernel
private theorem check18_2 : sample.check ((15,32),3816) entries=true := by decide +kernel
private theorem check18_3 : sample.check ((15,33),3852) entries=true := by decide +kernel
private theorem check18_4 : sample.check ((15,34),3840) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((15,35),3810) entries=true := by decide +kernel
private theorem check18_6 : sample.check ((15,36),3730) entries=true := by decide +kernel
private theorem check18_7 : sample.check ((15,37),3629) entries=true := by decide +kernel
private theorem check18_8 : sample.check ((16,30),3494) entries=true := by decide +kernel
private theorem check18_9 : sample.check ((16,31),3584) entries=true := by decide +kernel
private theorem check18_10 : sample.check ((16,32),3660) entries=true := by decide +kernel
private theorem check18_11 : sample.check ((16,33),3688) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,30),3668) entries && (sample.check ((15,31),3765) entries && (sample.check ((15,32),3816) entries && (sample.check ((15,33),3852) entries && (sample.check ((15,34),3840) entries && (sample.check ((15,35),3810) entries && (sample.check ((15,36),3730) entries && (sample.check ((15,37),3629) entries && (sample.check ((16,30),3494) entries && (sample.check ((16,31),3584) entries && (sample.check ((16,32),3660) entries && (sample.check ((16,33),3688) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N41
