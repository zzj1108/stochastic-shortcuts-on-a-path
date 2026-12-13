import Appendix.RC58Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N58
open Cert
private theorem check30_0 : sample.check ((22,48),11008) entries=true := by decide +kernel
private theorem check30_1 : sample.check ((22,49),10946) entries=true := by decide +kernel
private theorem check30_2 : sample.check ((22,50),10857) entries=true := by decide +kernel
theorem block30 : group30.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((22,48),11008) entries && (sample.check ((22,49),10946) entries && (sample.check ((22,50),10857) entries && (true))))=true
  simp only [check30_0,check30_1,check30_2,Bool.true_and]
end Shortcuts.Appendix.N58
