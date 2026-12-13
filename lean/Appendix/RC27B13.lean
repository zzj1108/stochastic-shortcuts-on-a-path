import Appendix.RC27Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N27
open Cert
private theorem check13_0 : sample.check ((13,23),806) entries=true := by decide +kernel
private theorem check13_1 : sample.check ((13,24),780) entries=true := by decide +kernel
theorem block13 : group13.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((13,23),806) entries && (sample.check ((13,24),780) entries && (true)))=true
  simp only [check13_0,check13_1,Bool.true_and]
end Shortcuts.Appendix.N27
