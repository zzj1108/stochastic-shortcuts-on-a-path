import Appendix.RC28Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N28
open Cert
private theorem check7_0 : sample.check ((10,24),1167) entries=true := by decide +kernel
theorem block7 : group7.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((10,24),1167) entries && (true))=true
  simp only [check7_0,Bool.true_and]
end Shortcuts.Appendix.N28
