import Appendix.RC48Data
set_option autoImplicit false
set_option exponentiation.threshold 100000
set_option maxHeartbeats 0
set_option maxRecDepth 12000
namespace Shortcuts.Appendix.N48
open Cert
private theorem check20_0 : sample.check ((18,40),6177) entries=true := by decide +kernel
private theorem check20_1 : sample.check ((18,41),6116) entries=true := by decide +kernel
private theorem check20_2 : sample.check ((18,42),6032) entries=true := by decide +kernel
theorem block20 : group20.all (fun z=>sample.check z entries)=true := by
  change (sample.check ((18,40),6177) entries && (sample.check ((18,41),6116) entries && (sample.check ((18,42),6032) entries && (true))))=true
  simp only [check20_0,check20_1,check20_2,Bool.true_and]
end Shortcuts.Appendix.N48
