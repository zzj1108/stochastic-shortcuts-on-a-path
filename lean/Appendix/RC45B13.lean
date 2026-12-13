import Appendix.RC45Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N45
open Cert
private theorem check13_0 : sample.check ((14,37),5500) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((14,38),5462) entries=true := by decide +kernel
private theorem check13_2 : sample.check ((14,39),5372) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((14,40),5261) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((15,33),5196) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((15,34),5280) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((15,35),5350) entries=true := by decide +kernel
private theorem check13_7 : sample.check ((15,36),5370) entries=true := by decide +kernel
private theorem check13_8 : sample.check ((15,37),5373) entries=true := by decide +kernel
private theorem check13_9 : sample.check ((15,38),5324) entries=true := by decide +kernel
private theorem check13_10 : sample.check ((15,39),5255) entries=true := by decide +kernel
private theorem check13_11 : sample.check ((15,40),5132) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,37),5500) entries && (sample.check ((14,38),5462) entries && (sample.check ((14,39),5372) entries && (sample.check ((14,40),5261) entries && (sample.check ((15,33),5196) entries && (sample.check ((15,34),5280) entries && (sample.check ((15,35),5350) entries && (sample.check ((15,36),5370) entries && (sample.check ((15,37),5373) entries && (sample.check ((15,38),5324) entries && (sample.check ((15,39),5255) entries && (sample.check ((15,40),5132) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N45
