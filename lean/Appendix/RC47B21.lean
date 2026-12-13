import Appendix.RC47Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N47
open Cert
private theorem check21_0 : sample.check ((17,42),5636) entries=true := by decide +kernel
private theorem check21_1 : sample.check ((18,36),5613) entries=true := by decide +kernel
private theorem check21_2 : sample.check ((18,37),5676) entries=true := by decide +kernel
private theorem check21_3 : sample.check ((18,38),5721) entries=true := by decide +kernel
private theorem check21_4 : sample.check ((18,39),5710) entries=true := by decide +kernel
private theorem check21_5 : sample.check ((18,40),5678) entries=true := by decide +kernel
private theorem check21_6 : sample.check ((18,41),5588) entries=true := by decide +kernel
private theorem check21_7 : sample.check ((19,39),5512) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,42),5636) entries && (sample.check ((18,36),5613) entries && (sample.check ((18,37),5676) entries && (sample.check ((18,38),5721) entries && (sample.check ((18,39),5710) entries && (sample.check ((18,40),5678) entries && (sample.check ((18,41),5588) entries && (sample.check ((19,39),5512) entries && (true)))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,Bool.true_and]
end Shortcuts.Appendix.N47
