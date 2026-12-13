import Appendix.RC25Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N25
open Cert
private theorem check12_0 : sample.check ((12,23),580) entries=true := by decide +kernel
private theorem check12_1 : sample.check ((13,21),559) entries=true := by decide +kernel
theorem block12 : group12.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((12,23),580) entries && (sample.check ((13,21),559) entries && (true)))=true
  simp only [check12_0,check12_1,Bool.true_and]
end Shortcuts.Appendix.N25
