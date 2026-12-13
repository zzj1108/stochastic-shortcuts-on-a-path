import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private theorem check28_0 : sample.check ((20,45),11480) entries=true := by decide +kernel
private theorem check28_1 : sample.check ((20,46),11558) entries=true := by decide +kernel
private theorem check28_2 : sample.check ((20,47),11570) entries=true := by decide +kernel
private theorem check28_3 : sample.check ((20,48),11559) entries=true := by decide +kernel
private theorem check28_4 : sample.check ((20,49),11480) entries=true := by decide +kernel
private theorem check28_5 : sample.check ((20,50),11375) entries=true := by decide +kernel
private theorem check28_6 : sample.check ((20,51),11200) entries=true := by decide +kernel
private theorem check28_7 : sample.check ((20,52),10996) entries=true := by decide +kernel
private theorem check28_8 : sample.check ((20,53),10720) entries=true := by decide +kernel
private theorem check28_9 : sample.check ((21,42),10700) entries=true := by decide +kernel
private theorem check28_10 : sample.check ((21,43),10915) entries=true := by decide +kernel
private theorem check28_11 : sample.check ((21,44),11066) entries=true := by decide +kernel
theorem block28 : group28.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((20,45),11480) entries && (sample.check ((20,46),11558) entries && (sample.check ((20,47),11570) entries && (sample.check ((20,48),11559) entries && (sample.check ((20,49),11480) entries && (sample.check ((20,50),11375) entries && (sample.check ((20,51),11200) entries && (sample.check ((20,52),10996) entries && (sample.check ((20,53),10720) entries && (sample.check ((21,42),10700) entries && (sample.check ((21,43),10915) entries && (sample.check ((21,44),11066) entries && (true)))))))))))))=true
  simp only [check28_0,check28_1,check28_2,check28_3,check28_4,check28_5,check28_6,check28_7,check28_8,check28_9,check28_10,check28_11,Bool.true_and]
end Shortcuts.Appendix.N58
