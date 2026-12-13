import Appendix.RC33Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N33
open Cert
private theorem check16_0 : sample.check ((14,30),1648) entries=true := by decide +kernel
private theorem check16_1 : sample.check ((15,27),1636) entries=true := by decide +kernel
private theorem check16_2 : sample.check ((15,28),1630) entries=true := by decide +kernel
theorem block16 : group16.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((14,30),1648) entries && (sample.check ((15,27),1636) entries && (sample.check ((15,28),1630) entries && (true))))=true
  simp only [check16_0,check16_1,check16_2,Bool.true_and]
end Shortcuts.Appendix.N33
