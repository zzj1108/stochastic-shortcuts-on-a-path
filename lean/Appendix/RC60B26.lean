import Appendix.RC60Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N60
open Cert
private theorem check26_0 : sample.check ((22,50),12437) entries=true := by decide +kernel
private theorem check26_1 : sample.check ((22,51),12348) entries=true := by decide +kernel
theorem block26 : group26.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((22,50),12437) entries && (sample.check ((22,51),12348) entries && (true)))=true
  simp only [check26_0,check26_1,Bool.true_and]
end Shortcuts.Appendix.N60
