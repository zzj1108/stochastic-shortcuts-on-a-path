import Appendix.RC35Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N35
open Cert
private theorem check17_0 : sample.check ((15,31),2031) entries=true := by decide +kernel
theorem block17 : group17.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((15,31),2031) entries && (true))=true
  simp only [check17_0,Bool.true_and]
end Shortcuts.Appendix.N35
