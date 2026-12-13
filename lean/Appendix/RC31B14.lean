import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private theorem check14_0 : sample.check ((12,29),1368) entries=true := by decide +kernel
private theorem check14_1 : sample.check ((13,23),1374) entries=true := by decide +kernel
private theorem check14_2 : sample.check ((13,24),1420) entries=true := by decide +kernel
private theorem check14_3 : sample.check ((13,25),1454) entries=true := by decide +kernel
private theorem check14_4 : sample.check ((13,26),1450) entries=true := by decide +kernel
private theorem check14_5 : sample.check ((13,27),1431) entries=true := by decide +kernel
private theorem check14_6 : sample.check ((13,28),1372) entries=true := by decide +kernel
private theorem check14_7 : sample.check ((14,25),1340) entries=true := by decide +kernel
private theorem check14_8 : sample.check ((14,26),1355) entries=true := by decide +kernel
private theorem check14_9 : sample.check ((14,27),1330) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,29),1368) entries && (sample.check ((13,23),1374) entries && (sample.check ((13,24),1420) entries && (sample.check ((13,25),1454) entries && (sample.check ((13,26),1450) entries && (sample.check ((13,27),1431) entries && (sample.check ((13,28),1372) entries && (sample.check ((14,25),1340) entries && (sample.check ((14,26),1355) entries && (sample.check ((14,27),1330) entries && (true)))))))))))=true
  simp only [check14_0,check14_1,check14_2,check14_3,check14_4,check14_5,check14_6,check14_7,check14_8,check14_9,Bool.true_and]
end Shortcuts.Appendix.N31
