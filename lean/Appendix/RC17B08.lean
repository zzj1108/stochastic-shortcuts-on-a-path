import Appendix.RC17Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N17
open Cert
private theorem check8_0 : sample.check ((11,16),74) entries=true := by decide +kernel
theorem block8 : group8.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((11,16),74) entries && (true))=true
  simp only [check8_0,Bool.true_and]
end Shortcuts.Appendix.N17
