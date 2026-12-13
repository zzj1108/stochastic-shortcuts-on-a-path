import Appendix.RC43Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N43
open Cert
private theorem check18_0 : sample.check ((14,38),4530) entries=true := by decide +kernel
private theorem check18_1 : sample.check ((14,39),4388) entries=true := by decide +kernel
private theorem check18_2 : sample.check ((14,40),4223) entries=true := by decide +kernel
private theorem check18_3 : sample.check ((15,30),4200) entries=true := by decide +kernel
private theorem check18_4 : sample.check ((15,31),4343) entries=true := by decide +kernel
private theorem check18_5 : sample.check ((15,32),4440) entries=true := by decide +kernel
private theorem check18_6 : sample.check ((15,33),4524) entries=true := by decide +kernel
private theorem check18_7 : sample.check ((15,34),4560) entries=true := by decide +kernel
private theorem check18_8 : sample.check ((15,35),4580) entries=true := by decide +kernel
private theorem check18_9 : sample.check ((15,36),4550) entries=true := by decide +kernel
private theorem check18_10 : sample.check ((15,37),4501) entries=true := by decide +kernel
private theorem check18_11 : sample.check ((15,38),4400) entries=true := by decide +kernel
theorem block18 : group18.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,38),4530) entries && (sample.check ((14,39),4388) entries && (sample.check ((14,40),4223) entries && (sample.check ((15,30),4200) entries && (sample.check ((15,31),4343) entries && (sample.check ((15,32),4440) entries && (sample.check ((15,33),4524) entries && (sample.check ((15,34),4560) entries && (sample.check ((15,35),4580) entries && (sample.check ((15,36),4550) entries && (sample.check ((15,37),4501) entries && (sample.check ((15,38),4400) entries && (true)))))))))))))=true
  simp only [check18_0,check18_1,check18_2,check18_3,check18_4,check18_5,check18_6,check18_7,check18_8,check18_9,check18_10,check18_11,Bool.true_and]
end Shortcuts.Appendix.N43
