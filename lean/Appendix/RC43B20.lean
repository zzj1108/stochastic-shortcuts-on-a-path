import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private theorem check20_0 : sample.check ((17,34),4216) entries=true := by decide +kernel
private theorem check20_1 : sample.check ((17,35),4252) entries=true := by decide +kernel
private theorem check20_2 : sample.check ((17,36),4236) entries=true := by decide +kernel
private theorem check20_3 : sample.check ((17,37),4200) entries=true := by decide +kernel
private theorem check20_4 : sample.check ((17,38),4110) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,34),4216) entries && (sample.check ((17,35),4252) entries && (sample.check ((17,36),4236) entries && (sample.check ((17,37),4200) entries && (sample.check ((17,38),4110) entries && (true))))))=true
  simp only [check20_0,check20_1,check20_2,check20_3,check20_4,Bool.true_and]
end Shortcuts.Appendix.N43
