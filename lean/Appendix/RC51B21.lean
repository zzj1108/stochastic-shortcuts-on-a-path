import Appendix.RC51Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N51
open Cert
private theorem check21_0 : sample.check ((17,45),7622) entries=true := by decide +kernel
private theorem check21_1 : sample.check ((17,46),7434) entries=true := by decide +kernel
private theorem check21_2 : sample.check ((18,37),7332) entries=true := by decide +kernel
private theorem check21_3 : sample.check ((18,38),7489) entries=true := by decide +kernel
private theorem check21_4 : sample.check ((18,39),7590) entries=true := by decide +kernel
private theorem check21_5 : sample.check ((18,40),7674) entries=true := by decide +kernel
private theorem check21_6 : sample.check ((18,41),7700) entries=true := by decide +kernel
private theorem check21_7 : sample.check ((18,42),7706) entries=true := by decide +kernel
private theorem check21_8 : sample.check ((18,43),7652) entries=true := by decide +kernel
private theorem check21_9 : sample.check ((18,44),7575) entries=true := by decide +kernel
private theorem check21_10 : sample.check ((18,45),7436) entries=true := by decide +kernel
private theorem check21_11 : sample.check ((18,46),7271) entries=true := by decide +kernel
theorem block21 : group21.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,45),7622) entries && (sample.check ((17,46),7434) entries && (sample.check ((18,37),7332) entries && (sample.check ((18,38),7489) entries && (sample.check ((18,39),7590) entries && (sample.check ((18,40),7674) entries && (sample.check ((18,41),7700) entries && (sample.check ((18,42),7706) entries && (sample.check ((18,43),7652) entries && (sample.check ((18,44),7575) entries && (sample.check ((18,45),7436) entries && (sample.check ((18,46),7271) entries && (true)))))))))))))=true
  simp only [check21_0,check21_1,check21_2,check21_3,check21_4,check21_5,check21_6,check21_7,check21_8,check21_9,check21_10,check21_11,Bool.true_and]
end Shortcuts.Appendix.N51
