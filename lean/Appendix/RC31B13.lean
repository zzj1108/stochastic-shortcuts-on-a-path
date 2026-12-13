import Appendix.RC31Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N31
open Cert
private theorem check13_0 : sample.check ((11,27),1595) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((11,28),1528) entries=true := by decide +kernel
private theorem check13_2 : sample.check ((11,29),1444) entries=true := by decide +kernel
private theorem check13_3 : sample.check ((11,30),1320) entries=true := by decide +kernel
private theorem check13_4 : sample.check ((12,21),1324) entries=true := by decide +kernel
private theorem check13_5 : sample.check ((12,22),1419) entries=true := by decide +kernel
private theorem check13_6 : sample.check ((12,23),1480) entries=true := by decide +kernel
private theorem check13_7 : sample.check ((12,24),1531) entries=true := by decide +kernel
private theorem check13_8 : sample.check ((12,25),1546) entries=true := by decide +kernel
private theorem check13_9 : sample.check ((12,26),1548) entries=true := by decide +kernel
private theorem check13_10 : sample.check ((12,27),1512) entries=true := by decide +kernel
private theorem check13_11 : sample.check ((12,28),1460) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,27),1595) entries && (sample.check ((11,28),1528) entries && (sample.check ((11,29),1444) entries && (sample.check ((11,30),1320) entries && (sample.check ((12,21),1324) entries && (sample.check ((12,22),1419) entries && (sample.check ((12,23),1480) entries && (sample.check ((12,24),1531) entries && (sample.check ((12,25),1546) entries && (sample.check ((12,26),1548) entries && (sample.check ((12,27),1512) entries && (sample.check ((12,28),1460) entries && (true)))))))))))))=true
  simp only [check13_0,check13_1,check13_2,check13_3,check13_4,check13_5,check13_6,check13_7,check13_8,check13_9,check13_10,check13_11,Bool.true_and]
end Shortcuts.Appendix.N31
