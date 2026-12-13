import Appendix.RC20Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N20
open Cert
private theorem check14_0 : sample.check ((16,19),34) entries=true := by decide +kernel
theorem block14 : group14.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,19),34) entries && (true))=true
  simp only [check14_0,Bool.true_and]
end Shortcuts.Appendix.N20
