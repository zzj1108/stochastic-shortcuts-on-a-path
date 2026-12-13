import Appendix.RC59Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N59
open Cert
private theorem check26_0 : sample.check ((21,52),11620) entries=true := by decide +kernel
private theorem check26_1 : sample.check ((22,46),11618) entries=true := by decide +kernel
private theorem check26_2 : sample.check ((22,47),11684) entries=true := by decide +kernel
private theorem check26_3 : sample.check ((22,48),11727) entries=true := by decide +kernel
private theorem check26_4 : sample.check ((22,49),11700) entries=true := by decide +kernel
private theorem check26_5 : sample.check ((22,50),11647) entries=true := by decide +kernel
theorem block26 : group26.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((21,52),11620) entries && (sample.check ((22,46),11618) entries && (sample.check ((22,47),11684) entries && (sample.check ((22,48),11727) entries && (sample.check ((22,49),11700) entries && (sample.check ((22,50),11647) entries && (true)))))))=true
  simp only [check26_0,check26_1,check26_2,check26_3,check26_4,check26_5,Bool.true_and]
end Shortcuts.Appendix.N59
