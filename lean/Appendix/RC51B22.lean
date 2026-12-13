import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private theorem check22_0 : sample.check ((19,39),7356) entries=true := by decide +kernel
private theorem check22_1 : sample.check ((19,40),7430) entries=true := by decide +kernel
private theorem check22_2 : sample.check ((19,41),7485) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((19,42),7480) entries=true := by decide +kernel
private theorem check22_4 : sample.check ((19,43),7453) entries=true := by decide +kernel
private theorem check22_5 : sample.check ((19,44),7364) entries=true := by decide +kernel
private theorem check22_6 : sample.check ((19,45),7250) entries=true := by decide +kernel
private theorem check22_7 : sample.check ((20,41),7230) entries=true := by decide +kernel
private theorem check22_8 : sample.check ((20,42),7254) entries=true := by decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((19,39),7356) entries && (sample.check ((19,40),7430) entries && (sample.check ((19,41),7485) entries && (sample.check ((19,42),7480) entries && (sample.check ((19,43),7453) entries && (sample.check ((19,44),7364) entries && (sample.check ((19,45),7250) entries && (sample.check ((20,41),7230) entries && (sample.check ((20,42),7254) entries && (true))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,Bool.true_and]
end Shortcuts.Appendix.N51
