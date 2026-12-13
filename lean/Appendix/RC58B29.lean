import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private theorem check29_0 : sample.check ((21,45),11198) entries=true := by decide +kernel
private theorem check29_1 : sample.check ((21,46),11264) entries=true := by decide +kernel
private theorem check29_2 : sample.check ((21,47),11308) entries=true := by decide +kernel
private theorem check29_3 : sample.check ((21,48),11284) entries=true := by decide +kernel
private theorem check29_4 : sample.check ((21,49),11235) entries=true := by decide +kernel
private theorem check29_5 : sample.check ((21,50),11116) entries=true := by decide +kernel
private theorem check29_6 : sample.check ((21,51),10969) entries=true := by decide +kernel
private theorem check29_7 : sample.check ((21,52),10750) entries=true := by decide +kernel
private theorem check29_8 : sample.check ((22,44),10747) entries=true := by decide +kernel
private theorem check29_9 : sample.check ((22,45),10868) entries=true := by decide +kernel
private theorem check29_10 : sample.check ((22,46),10968) entries=true := by decide +kernel
private theorem check29_11 : sample.check ((22,47),11000) entries=true := by decide +kernel
theorem block29 : group29.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((21,45),11198) entries && (sample.check ((21,46),11264) entries && (sample.check ((21,47),11308) entries && (sample.check ((21,48),11284) entries && (sample.check ((21,49),11235) entries && (sample.check ((21,50),11116) entries && (sample.check ((21,51),10969) entries && (sample.check ((21,52),10750) entries && (sample.check ((22,44),10747) entries && (sample.check ((22,45),10868) entries && (sample.check ((22,46),10968) entries && (sample.check ((22,47),11000) entries && (true)))))))))))))=true
  simp only [check29_0,check29_1,check29_2,check29_3,check29_4,check29_5,check29_6,check29_7,check29_8,check29_9,check29_10,check29_11,Bool.true_and]
end Shortcuts.Appendix.N58
