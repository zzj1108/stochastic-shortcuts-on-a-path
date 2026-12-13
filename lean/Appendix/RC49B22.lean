import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private theorem check22_0 : sample.check ((18,42),6590) entries=true := by decide +kernel
private theorem check22_1 : sample.check ((18,43),6476) entries=true := by decide +kernel
private theorem check22_2 : sample.check ((18,44),6337) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((19,38),6360) entries=true := by decide +kernel
private theorem check22_4 : sample.check ((19,39),6434) entries=true := by decide +kernel
private theorem check22_5 : sample.check ((19,40),6450) entries=true := by decide +kernel
private theorem check22_6 : sample.check ((19,41),6445) entries=true := by decide +kernel
private theorem check22_7 : sample.check ((19,42),6380) entries=true := by decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,42),6590) entries && (sample.check ((18,43),6476) entries && (sample.check ((18,44),6337) entries && (sample.check ((19,38),6360) entries && (sample.check ((19,39),6434) entries && (sample.check ((19,40),6450) entries && (sample.check ((19,41),6445) entries && (sample.check ((19,42),6380) entries && (true)))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,Bool.true_and]
end Shortcuts.Appendix.N49
