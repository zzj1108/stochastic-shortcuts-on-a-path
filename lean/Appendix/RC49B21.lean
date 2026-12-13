import Appendix.RC49Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N49
open Cert
private theorem check21_0 : sample.check ((17,39),6865) entries=true := by decide +kernel
private theorem check21_1 : sample.check ((17,40),6864) entries=true := by decide +kernel
private theorem check21_2 : sample.check ((17,41),6843) entries=true := by decide +kernel
private theorem check21_3 : sample.check ((17,42),6764) entries=true := by decide +kernel
private theorem check21_4 : sample.check ((17,43),6662) entries=true := by decide +kernel
private theorem check21_5 : sample.check ((17,44),6500) entries=true := by decide +kernel
private theorem check21_6 : sample.check ((18,36),6387) entries=true := by decide +kernel
private theorem check21_7 : sample.check ((18,37),6504) entries=true := by decide +kernel
private theorem check21_8 : sample.check ((18,38),6605) entries=true := by decide +kernel
private theorem check21_9 : sample.check ((18,39),6650) entries=true := by decide +kernel
private theorem check21_10 : sample.check ((18,40),6676) entries=true := by decide +kernel
private theorem check21_11 : sample.check ((18,41),6644) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,39),6865) entries && (sample.check ((17,40),6864) entries && (sample.check ((17,41),6843) entries && (sample.check ((17,42),6764) entries && (sample.check ((17,43),6662) entries && (sample.check ((17,44),6500) entries && (sample.check ((18,36),6387) entries && (sample.check ((18,37),6504) entries && (sample.check ((18,38),6605) entries && (sample.check ((18,39),6650) entries && (sample.check ((18,40),6676) entries && (sample.check ((18,41),6644) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N49
