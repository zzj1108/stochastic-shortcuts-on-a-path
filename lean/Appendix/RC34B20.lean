import Appendix.RC34Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N34
open Cert
private theorem check20_0 : sample.check ((16,31),1624) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((16,31),1624) entries && (true))=true
  simp only [check20_0,Bool.true_and]
end Shortcuts.Appendix.N34
