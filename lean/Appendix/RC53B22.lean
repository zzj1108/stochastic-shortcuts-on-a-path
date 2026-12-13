import Appendix.RC53Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N53
open Cert
private theorem check22_0 : sample.check ((17,49),8197) entries=true := by decide +kernel
private theorem check22_1 : sample.check ((18,38),8373) entries=true := by decide +kernel
private theorem check22_2 : sample.check ((18,39),8530) entries=true := by decide +kernel
private theorem check22_3 : sample.check ((18,40),8672) entries=true := by decide +kernel
private theorem check22_4 : sample.check ((18,41),8756) entries=true := by decide +kernel
private theorem check22_5 : sample.check ((18,42),8822) entries=true := by decide +kernel
private theorem check22_6 : sample.check ((18,43),8828) entries=true := by decide +kernel
private theorem check22_7 : sample.check ((18,44),8813) entries=true := by decide +kernel
private theorem check22_8 : sample.check ((18,45),8736) entries=true := by decide +kernel
private theorem check22_9 : sample.check ((18,46),8635) entries=true := by decide +kernel
private theorem check22_10 : sample.check ((18,47),8470) entries=true := by decide +kernel
private theorem check22_11 : sample.check ((18,48),8278) entries=true := by decide +kernel
theorem block22 : group22.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((17,49),8197) entries && (sample.check ((18,38),8373) entries && (sample.check ((18,39),8530) entries && (sample.check ((18,40),8672) entries && (sample.check ((18,41),8756) entries && (sample.check ((18,42),8822) entries && (sample.check ((18,43),8828) entries && (sample.check ((18,44),8813) entries && (sample.check ((18,45),8736) entries && (sample.check ((18,46),8635) entries && (sample.check ((18,47),8470) entries && (sample.check ((18,48),8278) entries && (true)))))))))))))=true
  simp only [check22_0,check22_1,check22_2,check22_3,check22_4,check22_5,check22_6,check22_7,check22_8,check22_9,check22_10,check22_11,Bool.true_and]
end Shortcuts.Appendix.N53
