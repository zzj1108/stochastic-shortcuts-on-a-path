import Appendix.RC21Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N21
open Cert
private theorem check5_0 : sample.check ((8,17),452) entries=true := by decide +kernel
private theorem check5_1 : sample.check ((8,18),449) entries=true := by decide +kernel
theorem block5 : group5.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((8,17),452) entries && (sample.check ((8,18),449) entries && (true)))=true
  simp only [check5_0,check5_1,Bool.true_and]
end Shortcuts.Appendix.N21
